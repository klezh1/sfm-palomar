module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Subquadratic value queries for exact submodular minimization

Fix a finite ground set. A fair bit string selects a deterministic plan before
the oracle is specified. Each internal node asks for the value of one subset.
Its next node depends on the signs of a fixed finite set of rational affine
forms in answers received so far. The plan can end early and return any subset.

The theorem bounds the number of queries on every run. For each submodular
oracle, at least two thirds of the strings produce an exact minimizer. No
bound on the size of the plans or the time to compute them is asserted here.
-/

@[expose] public section
namespace SFM
open Finset
open scoped Classical
noncomputable section

namespace Transfer

/-- A plan with query addresses in Q, finite observations in A in our application,
output in Y and at most d calls. A query consumes one unit of depth. -/
inductive Plan (Q A Y : Type) : ℕ → Type
  | output {d} (y : Y) : Plan Q A Y d
  | query {d} (q : Q) (next : A → Plan Q A Y d) : Plan Q A Y (d+1)

end Transfer

namespace Kernels
variable {Q : Type}

/-- A rational affine function of the entries of a value table. -/
structure Form (Q : Type) where
  constant : ℚ
  coeff : Q → ℚ

/-- Every entry with a nonzero coefficient has already been queried. -/
def Form.Supported (a : Form Q) (h : List Q) : Prop :=
  ∀ q, q ∉ h → a.coeff q = 0

/-- The two forms in a ratio test. Only ordinary sign tests are used below. -/
structure Ratio (Q : Type) where
  num : Form Q
  den : Form Q

/-- Evaluate a rational affine form on a real table without rounding. -/
def Form.eval [Fintype Q] (a : Form Q) (x : Q → ℝ) : ℝ :=
  (a.constant : ℝ) + ∑ q, (a.coeff q : ℝ) * x q

/-- A list of forms indexed by I and pairs indexed by J. The oracle
interpreter below uses only the first field. -/
structure Menu (Q I J : Type) where
  form : I → Form Q
  ratio : J → Ratio Q

namespace Menu
variable {I J : Type} (M : Menu Q I J)

/-- One pair of weak inequalities for each form. -/
abbrev Signs (I : Type) := I → Bool × Bool

/-- A test involving any unqueried entry receives a fixed default reply. -/
def restrictSigns (h : List Q) (a : Signs I) : Signs I :=
  fun i => if (M.form i).Supported h then a i else (false, false)

/-- Record whether each value is nonnegative and whether it is nonpositive. -/
def signs [Fintype Q] (x : Q → ℝ) : Signs I :=
  fun i => (decide (0 ≤ (M.form i).eval x), decide ((M.form i).eval x ≤ 0))

end Menu
end Kernels

open Kernels
namespace FiniteMenu
variable {Q : Type}

/-- Index the forms by their members and the auxiliary pairs by the product. -/
def menu (F : Finset (Form Q)) : Menu Q ↥F (↥F × ↥F) where
  form i := i.val
  ratio j := ⟨j.1.val, j.2.val⟩

/-- All signs supported on the query history, with defaults elsewhere. -/
def observe [Fintype Q] (F : Finset (Form Q)) (x : Q → ℝ) (h : List Q) :=
  (menu F).restrictSigns h ((menu F).signs x)

end FiniteMenu

/-- An adaptive tree with a depth cap. Each question takes exactly one real
answer and cannot look at the rest of the oracle. -/
inductive ValueTree (Q Y : Type) : ℕ → Type
  | leaf {d} (y : Y) : ValueTree Q Y d
  | ask {d} (q : Q) (next : ℝ → ValueTree Q Y d) : ValueTree Q Y (d+1)

namespace ValueTree
variable {Q Y : Type}

/-- Run a tree on x and return the number of queries and the output.
Repeated addresses count each time. -/
def run (x : Q → ℝ) : {d : ℕ} → ValueTree Q Y d → ℕ × Y
  | _, .leaf y => (0,y)
  | _, .ask q next =>
    let z := run x (next (x q))
    (z.1 + 1,z.2)

namespace Affine
open FiniteMenu
variable {d : ℕ} (F : Finset (Form Q))

/-- A plan whose observation alphabet consists of sign pairs indexed by F. -/
abbrev Plan (F : Finset (Form Q)) (Y : Type) (d : ℕ) := Transfer.Plan Q (Menu.Signs ↥F) Y d

variable [Fintype Q] [DecidableEq Q]

/-- Interpret a plan with query history h and stored answers seen.
When q receives answer r, update that entry before taking the next branch. -/
def read (h : List Q) (seen : Q → ℝ) : {d : ℕ} → Plan F Y d → ValueTree Q Y d
  | _, .output y => .leaf y
  | _, .query q next => .ask q fun r =>
    let z := Function.update seen q r
    read (q :: h) z (next (observe F z (q :: h)))

/-- Start with no queries and a zero table independent of the oracle. -/
def tree (p : Plan F Y d) := read F [] (fun _ => 0) p

end Affine
end ValueTree
end

open Kernels ValueTree ValueTree.Affine

/-- On every sufficiently large ground set a fixed family of plans indexed
by b fair bits makes at most ⌈n^1.999999⌉ calls on every run. For each
real submodular function at least two thirds of the strings yield a minimizer. -/
theorem subquadratic_value_queries :
    ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      let d := ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1/1000000)⌉₊
      ∃ (b : ℕ) (F : Finset (Form (Finset α)))
          (p : (Fin b → Bool) → Plan F (Finset α) d),
        (∀ s f, (run f (tree F (p s))).1 ≤ d) ∧
        ∀ f : Finset α → ℝ, (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) →
          2 * 2^b ≤ 3 * (univ.filter fun s =>
            ∀ A, f (run f (tree F (p s))).2 ≤ f A).card := by
  sorry

end SFM
