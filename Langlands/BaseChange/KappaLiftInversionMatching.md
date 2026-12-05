# Matching orbital integrals under inversion

Setting of Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)* (1995), §3: `E/F` is a cyclic extension of nonarchimedean local fields of degree `d`
with generator `σ` (`IsCyclicAlgebra σ d`), `κ` is a character of `F^×` with kernel the norm
group `N_{E/F}(E^×)`, `H = GL_m(E)` sits in `G = GL_{md}(F)` through `restrictionEmbedding b m`,
and `AreKappaMatching` is the matching of orbital integrals of HH 3.6 (module
`Langlands.BaseChange.CyclicInductionTransfer`).

The main result, `AreKappaMatching.inversion`, says that matching survives inversion up to a
sign: if `φ` on `G` and `f` on `H` have matching orbital integrals, so do `g ↦ φ(g⁻¹)` and
`h ↦ κ(ε) f(h⁻¹)`, where

`ε = inversionSignUnit F d m = ∏_{0 ≤ i < j ≤ d−1} (−1)^{m²} = (−1)^{m² d(d−1)/2}`.

It is the matching step in the proof of HH 4.5, Proposition (c), given in
`Langlands.BaseChange.CyclicInductionKappaLiftContragredientProof`. HH (printed p. 149) prove
(c) differently, by a calculation with their Proposition 3.11 and the realizations
`g ↦ π(ᵗg⁻¹)` of `π̌` and `h ↦ τ(ᵗh⁻¹)` of `τ̌`; the Library proof works with the inverted test
functions instead. The sign comes from the transfer factor `Δ^H_G = Δ^{H,1}_G Δ^{H,2}_G` of
HH 3.2–3.3; `κ(ε) = ±1` (`inversionSignUnit_mul_self`).

## The transfer factor at `γ⁻¹`

- `charpoly_inv_eq_prod_of_splits`, `roots_charpoly_inv_of_splits`: when the characteristic
  polynomial of an invertible matrix `A` splits, that of `A⁻¹` is `∏ (X − a⁻¹)` over its roots
  `a`. This combines Mathlib's `Matrix.charpoly_inv` and `Matrix.reverse_charpoly` with the
  reverse of `∏ (X − a)`, which is `∏ (−a)(X − a⁻¹)`; both sides are monic.
- `resultant_charpoly_inv_of_isAlgClosed` and `charpolyResultant_inv`: for the resultant `r` of
  characteristic polynomials (HH 3.2), `r(γ⁻¹, δ⁻¹) = (−1)^{m²} r(γ, δ) / (det γ det δ)^m` in
  `GL_m(K)`, `K` any field. Over an algebraic closure, `r(γ, δ) = ∏ (a − b)` over the
  eigenvalues `a` of `γ` and `b` of `δ` (`Polynomial.resultant_eq_prod_roots_sub`), and
  `a⁻¹ − b⁻¹ = −(a − b) a⁻¹ b⁻¹`; the product of the eigenvalues is the determinant. The
  identity descends to `K` because the resultant commutes with the field embedding
  (`Polynomial.resultant_map_map`).
- `prod_Ioi_mul_eq_prod_pow`: `∏_{i<j} a_i a_j = ∏_i a_i^{d−1}` over `Fin d`.
- `cyclicResultantProduct_inv`: for `Δ̃(γ) = ∏_{i<j} r(σ^i γ, σ^j γ)` (HH 3.2),
  `Δ̃(γ⁻¹) = ∏_{i<j} (−1)^{m²} · Δ̃(γ) · N_{E/F}(det γ)^{−(d−1)m}`, using
  `det(σ^i γ) = σ^i(det γ)` and `∏_i σ^i(x) = N_{E/F}(x)` (`prod_pow_apply_eq_norm`).
- `inductionTransferFactorTwo_inv`: `Δ^{H,2}_G(γ⁻¹) = κ(ε) Δ^{H,2}_G(γ)`. By the previous item
  `e₀ Δ̃(γ⁻¹) = u · e₀ Δ̃(γ)` for the unit `u = ε N_{E/F}(det γ)^{−(d−1)m}` of `F`, so
  `e₀ Δ̃(γ⁻¹)` lies in `F^×` exactly when `e₀ Δ̃(γ)` does, and then `κ(u) = κ(ε)` because `κ`
  is trivial on norms. Otherwise both values are `0`.
- `adMat_inv_eq_reindex_transpose`, `weylDiscriminantRing_inv`, `weylDiscriminant_inv_eq`: the
  matrix of `Ad(γ⁻¹) − 1` is the transpose of that of `Ad(γ) − 1` after swapping the two
  matrix indices, so the Weyl discriminants agree: `D(γ⁻¹) = D(γ)`.
- `inductionTransferFactorOne_inv`: `Δ^{H,1}_G(γ⁻¹) = Δ^{H,1}_G(γ)`, since
  `restrictionEmbedding b m` is a group homomorphism.
- `inductionTransferFactor_inv`: `Δ^H_G(γ⁻¹) = κ(ε) Δ^H_G(γ)`.

## Orbital integrals at `γ⁻¹`

- `glCentralizer_eq_of_eq_inv`: `γ` and `γ⁻¹` have the same centralizer.
- `orbitalIntegral_inv` and `kappaOrbitalIntegral_inv`: with the measure on the common orbit
  space carried over by `leftQuotientEquivOfEq`, the orbital integral of `f` at `γ⁻¹` is the
  orbital integral of `g ↦ f(g⁻¹)` at `γ`, since `x⁻¹ γ⁻¹ x = (x⁻¹ γ x)⁻¹`. The same holds for
  the `κ`-orbital integral of HH 3.4, in both cases of its definition (the condition that
  `κ ∘ det` be trivial on the centralizer is the same for `γ` and `γ⁻¹`).
- `orbitalIntegral_const_mul_left`: orbital integrals are homogeneous in the function.

## Proof of `AreKappaMatching.inversion`

Let `γ ∈ H` with `ι(γ)` regular semisimple in `G`, and take measures `μT_H`, `μT_G` on the
centralizers and compatible quotient measures `ν_H`, `ν_G` as in `KappaMatchAt`. Then `ι(γ⁻¹)`
is regular semisimple (`isRegularSemisimple_inv`, which uses `CharZero F`). Carry the measures
over to the centralizers of `γ⁻¹` and `ι(γ⁻¹)` (equal subgroups:
`subgroupContinuousMulEquivOfEq`, `leftQuotientEquivOfEq`, `isCompatible_of_eq`); the condition
that the two centralizer measures agree in `G` is preserved. The matching of `φ` and `f` at
`γ⁻¹` and the identities above give

`κ(ε) Δ^H_G(γ) Λ_κ(φ(·⁻¹), ι γ) = Λ(f(·⁻¹), γ)`,

and multiplying by `κ(ε)` (with `κ(ε)² = 1`) gives the matching identity for `φ(·⁻¹)` and
`κ(ε) f(·⁻¹)` at `γ`. The continuity of `restrictionEmbedding b m` is a hypothesis; it makes
the pushforwards of the centralizer measures compose.
