# Subquadratic value queries for exact submodular minimization

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Proof guide](docs/1.md) · [Theorem 19.2](https://github.com/klezh1/tcs-results/blob/59ba320fdd01a5c5ca42bb3da72b8832d0758cd2/preprints/01-exact-sfm/subquadratic-submodular-minimization.pdf#page=76) · [Metadata](formalization.yaml)

How many values of a set function must an algorithm read to find its minimum? This Lean 4 project proves a subquadratic bound for **exact minimization of an arbitrary real-valued submodular function**. The bound counts value queries. Auxiliary computation is unrestricted.

## The claim

Let $E$ be a finite set of size $n$. A query specifies $A\subseteq E$ and receives $f(A)$ exactly. For every sufficiently large $n$ there is a family of deterministic plans, indexed by strings of $b$ fair bits, chosen before the function $f$ is given. The bits are independent and uniform.

* On every input and every string the plan makes at most $\lceil n^{2-1/1{,}000{,}000}\rceil$ queries. Repetitions count, even on runs that fail.
* For every $f:2^E\to\mathbb R$ satisfying $f(A\cup B)+f(A\cap B)\le f(A)+f(B)$ for all $A,B$, at least two thirds of the strings return a subset attaining the minimum of $f$.

There is no restriction on signs, normalization, gaps between values or the size of a minimizer. Any minimizer suffices. Two identical plans indexed by different strings contribute separately to the probability.

The distinction matters in oracle complexity. [Chakrabarty et al.](https://arxiv.org/abs/1610.09800) obtain a range-dependent bound for exact integer minimization and an additive guarantee for bounded real values. [Graur, Jiang and Sidford](https://arxiv.org/abs/2309.16632) exploit a small minimizer. [Ene and Nguyen, Theorem 1](https://arxiv.org/pdf/2610.25403v2#page=2) give a strongly polynomial algorithm using $O(n^2\log n)$ queries. The result here saves a fixed power in the query count without a range or sparsity assumption. It gives no polynomial running-time guarantee. No claim of priority is made.

## What the comparison checks

[Comparator](comparator.json) selects one theorem, `SFM.subquadratic_value_queries`. The two modules are built separately.

* [Challenge.lean](Challenge.lean) imports only Mathlib modules. It defines a query plan, its observations and the execution cost. A node asks for one value. It can branch on signs of rational affine forms in answers already obtained. If a form needs an unqueried value, it receives a fixed default. The sole `sorry` is the intentional placeholder for the theorem to be checked.
* [Solution.lean](Solution.lean) supplies the same statement by applying [`SFM.subquadratic_fair_bits`](SFM/FairBits.lean). All proof modules are included here. The solution does not import the Challenge. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The threshold for “sufficiently large” is existential. The Lean statement uses a finite type with decidable equality for the ground set. The [proof guide](docs/1.md) explains the finite-prior argument, reuse of measurements and removal of the prior. It also identifies separate Lean results on finding the plans by exhaustive search. Those results are outside the selected comparison. The source paper's Appendix A estimates for setup time, storage and arithmetic have written proofs only.

## Build and check

Use [Lean 4.36.0](lean-toolchain) with the dependencies pinned in [lake-manifest.json](lake-manifest.json). The first build needs access to those dependencies. The Lake package retains the source project's identifier `jrp` for build compatibility. Only the SFM development and its comparison interface are included.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake --wfail build
lake build Challenge
lake env lean -j1 -DwarningAsError=true CheckSFM.lean
```

The cache step retrieves Mathlib build artifacts and may be omitted for a local source build. The default build covers the SFM library and Solution. The separate Challenge build emits the expected placeholder warning. [CheckSFM.lean](CheckSFM.lean) prints the source statements and audits the axioms used by visible declarations in the SFM modules.

For a sandboxed comparison on Linux with Bubblewrap installed, run the following from the repository root.

```sh
lake comparator
```

For a separate replay of the full library with Lean's own kernel, run `lake env leanchecker --fresh --verbose SFM`. On machines with limited memory, run the checks sequentially.

## Local checks

On 16 December 2026, the standalone project reused the pinned build of the unchanged SFM library and compiled both comparison modules. The local Comparator matched the statements and Lean's kernel accepted the Solution. The bundled con-ron in verified mode and NanoDa also accepted the Solution export. The axiom audit covered 1,787 SFM modules.

These checks ran on macOS without Comparator's Linux sandbox. Palomar runs its own verification on a public commit. The local checks establish no registry status.

## Provenance

This is a standalone extraction of the [original Lean development](https://github.com/klezh1/tcs-results/tree/59ba320fdd01a5c5ca42bb3da72b8832d0758cd2/lean) for the [working paper](https://github.com/klezh1/tcs-results/blob/59ba320fdd01a5c5ca42bb3da72b8832d0758cd2/preprints/01-exact-sfm/subquadratic-submodular-minimization.pdf). The proof sources in `SFM/` and `SFM.lean` are unchanged. The comparison interface and the project metadata were prepared for this extraction.

A human directed the investigation. The [source account](https://github.com/klezh1/tcs-results/blob/59ba320fdd01a5c5ca42bb3da72b8832d0758cd2/README.md) credits AI agents with almost all mathematical insights and describes minimal human intervention. Codex agents developed the Lean proof and prepared this extraction. The original owner disclaims credit for the discoveries. [formalization.yaml](formalization.yaml) records the production and review history. No independent human peer review is claimed.
