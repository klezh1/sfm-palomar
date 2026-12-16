module

public import SFM.FairBits

@[expose] public section
namespace SFM
open Finset
open scoped Classical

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
  exact SFM.subquadratic_fair_bits

end SFM
