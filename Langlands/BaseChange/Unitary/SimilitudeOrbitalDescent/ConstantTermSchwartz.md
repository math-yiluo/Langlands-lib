# Constant terms of Schwartz–Bruhat functions

Let `C` be a similitude model over a topological ring `S`, with hyperspecial level `K`. Let
`P` be a standard Levi shape with Levi `M` and parabolic radical `N`, and `θ` an endomorphism
of `C.G` with `θ(K) ⊆ K`. The normalized constant term of `f : C.G → ℂ` is

`f_P(m) = δ_P(m)^{1/2} ∫_N ∫_K f(k⁻¹ m u θ(k)) dk du`

(`SimilitudeModel.normalizedConstantTerm`). This module proves that `f_P` is a
Schwartz–Bruhat function on `M` whenever `f` is one on `C.G`. The constant-term map sends
test functions to test functions, which the descent of orbital integrals to Levi subgroups
uses [Labesse, Astérisque 257 (1999), pp. 90–91]. For bi-`K`-invariant `f`, the module
`SimilitudeNormPairConstantTerm.ConstantTerm` proves this (`normalizedConstantTerm_mem`);
here `f` is arbitrary.

## Results

- `hasCompactSupport_normalizedConstantTerm_of_schwartzBruhat`: `f_P` has compact support. If
  `f_P(m) ≠ 0`, some `f(k⁻¹ m u θ(k))` is nonzero. Then
  `m u = k (k⁻¹ m u θ(k)) θ(k)⁻¹ ∈ K · supp f · K`, a compact set. So `m` lies in the image,
  under the projection `parabolicLevi` from the standard parabolic to `M`, of the compact set
  `P ∩ K · supp f · K`. The standard parabolic is closed.
- `normalizedConstantTerm_mul_right_of_conj_mem`: let `f` be right invariant under a subgroup
  `V`, and let `m' ∈ M ∩ K` satisfy `θ(k)⁻¹ m' θ(k) ∈ V` for every `k ∈ K`. Then
  `f_P(m m') = f_P(m)`. Indeed
  `k⁻¹ m m' u θ(k) = k⁻¹ m (m' u m'⁻¹) θ(k) · θ(k)⁻¹ m' θ(k)`, so the integrand at `m m'` and
  `u` equals the integrand at `m` and `m' u m'⁻¹`. Conjugation by `m'` preserves the Haar
  measure of `N` because `δ_P(m') = 1` (`parabolicModulus_eq_one_of_mem_K`,
  `map_parabolicConj_of_parabolicModulus_eq_one`), and `δ_P(m m') = δ_P(m)`.
- `normalizedConstantTerm_mem_of_schwartzBruhat`: `f_P` lies in
  `schwartzBruhatSubmodule M`. By `Hecke.TestFunction.commonCompactOpenBiInvariance`, `f` is
  right invariant under a compact open subgroup `V`. Since `K` is compact,
  `Distribution.RenardCenter.exists_openSubgroup_conj_mem` gives an open subgroup `W` with
  `y W y⁻¹ ⊆ V` for all `y ∈ K`. The previous result applies to `m' ∈ M ∩ W ∩ K`, an open
  subgroup of `M`. Right invariance under an open subgroup gives local constancy
  (`isLocallyConstant_of_mul_right_invariant`).
