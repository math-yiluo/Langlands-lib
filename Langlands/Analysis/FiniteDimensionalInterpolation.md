# Interpolation in a finite-dimensional space of functions

Module `Langlands.Analysis.FiniteDimensionalInterpolation`, namespace `Langlands.Analysis`. It
uses Mathlib only. The statement is internal.

## Statement

* `exists_interpolation`. Let `X` be a type and `𝒫` a finite-dimensional subspace of the complex
  vector space of functions `X → ℂ`. There are a natural number `m`, points `x_1, …, x_m` of `X`
  and functions `ℓ_1, …, ℓ_m ∈ 𝒫` such that

  `p(x) = ∑_j p(x_j) ℓ_j(x)` for all `p ∈ 𝒫` and `x ∈ X`.

For the polynomials of degree at most `n` in one variable this is Lagrange interpolation at
`n + 1` distinct points. The general statement is elementary linear algebra and is not taken from
a source.

## Proof

Let `ev_x ∈ 𝒫^*` be the evaluation at `x ∈ X`. The evaluations span the dual space `𝒫^*`: a
vector `p ∈ 𝒫` annihilated by all of them is the zero function, and in finite dimension a
functional vanishing on the common kernel of a family of functionals lies in their span
(`FiniteDimensional.mem_span_of_iInf_ker_le_ker`). By `Submodule.exists_fun_fin_finrank_span_eq`
finitely many evaluations `ev_{x_1}, …, ev_{x_m}` already span `𝒫^*`. Then the linear map
`Ψ : 𝒫 → ℂ^m`, `p ↦ (p(x_j))_j`, is injective: if `Ψ(p) = 0`, every functional vanishes at `p`,
so `p = 0` (`Module.forall_dual_apply_eq_zero_iff`). An injective linear map between vector spaces
has a linear left inverse `R : ℂ^m → 𝒫` (`LinearMap.exists_leftInverse_of_injective`). With
`ℓ_j = R(e_j)` for the standard basis vectors `e_j`,
`p = R(Ψ(p)) = R(∑_j p(x_j) e_j) = ∑_j p(x_j) ℓ_j`.

## Use

In the module `Langlands.Global.AdelicLeviPairingSquareIntegrableKernel` the lemma is applied to
the finite-dimensional space `StandardParabolicFamily.splitOrbitSpace` of functions
`a ↦ ∑_k a^{λ_k} p_k(H(a))` on the positive split component of a standard parabolic subgroup, which
contains the orbits `a ↦ Λ^{T,R}φ(a z)` of a relatively truncated automorphic form.
