# Non-elliptic vanishing in characteristic polynomial coordinates

Module `Langlands.Representation.RealReductive.UnitaryCartan.NonEllipticVanishing`.

## Setting

`G = productUnitaryGroup ι n p` is the product over `i ∈ ι` of the unitary groups `U(r_i, n - r_i)`,
`r_i = min(p_i, n)`, of the forms `J_{p_i}` (no bound on `p` is imposed; a factor with
`p_i ≥ n` is the compact group `U(n)`), `μG` a Haar measure on `G`, and
`χ = charpolyCoeffs ι n p : G → (ι → Fin n → ℂ)` sends `g` to the coefficients of `X ^ k`,
`k < n`, of the characteristic polynomials of its factors. A point is regular when all these
polynomials have simple roots (`IsRegularPoint`) and elliptic when all their roots lie on the unit
circle (`IsEllipticPoint`).

## Definition

- `HasNonEllipticCoeffVanishing ι n p μG f`: for every continuous `φ : (ι → Fin n → ℂ) → ℂ` such
  that every `g ∈ G` with `χ(g) ∈ tsupport φ` is regular and not elliptic,
  `∫_G f(g) φ(χ(g)) dμG = 0`.

## Results

- `exists_nhds_integral_eq_zero` (local vanishing): assume the existence of stable class measures
  at every regular point (`UnitaryRegularStableClassMeasuresStatement ι n p`). Let `f` be a test
  function whose stable orbital integrals vanish at every regular non-elliptic point
  (`HasNonEllipticStableVanishing ι n p μG c f`, `c > 0`), and let `Z` be a set of coefficient
  families such that `χ(g) ∈ Z` implies that `g` is regular and not elliptic. Then every regular
  `γ` has a neighbourhood `N` of `χ(γ)` such that `∫_G f · (ψ ∘ χ) dμG = 0` for every continuous
  `ψ` vanishing outside `N` and with `ψ(z) ≠ 0 ⇒ z ∈ Z`.
- `hasNonEllipticCoeffVanishing`: under the same hypotheses on `f`,
  `HasNonEllipticCoeffVanishing ι n p μG f`.

## Proof

Local vanishing. The stable Weyl integration formula near a regular point
(`unitaryStableWeylIntegration`, the proof of `UnitaryStableWeylIntegrationStatement` in the
module `Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegrationProof`), applied
with orbit measures `M₀` at `γ` obtained from the stable class measures at `γ` by
`StableClassMeasures.nonempty_orbit` (module
`Langlands.Representation.RealReductive.UnitaryCartan.RegularMeasures`), gives a neighbourhood
`N` of `χ(γ)`, an open set `U` of regular points of the centralizer `T` of `γ`, and the identity

`∫_G f · (ψ ∘ χ) dμG = ∫_U ψ(χ(u)) · unitaryWeylJacobian γ u · SO_u(f) d(M₀.centralizer)(u)`

for every continuous `ψ` vanishing outside `N`, where `SO_u(f)` is the stable orbital integral
for any choice of stable class measures at the points of `U`. Choose them by
`UnitaryRegularStableClassMeasuresStatement`. At every `u` either
`ψ(χ(u)) = 0`, or `χ(u) ∈ Z`, so `u` is regular and not elliptic and `SO_u(f) = 0` by hypothesis;
the integrand vanishes identically.

Global vanishing. Given `φ` as in the definition, the set `K = tsupport f ∩ χ⁻¹(tsupport φ)` is
compact (test functions have compact support and `χ` is continuous), hence so is `χ(K)`. Each
point of `K` is regular and not elliptic, so local vanishing (with `Z = tsupport φ`) gives a
neighbourhood `N_g` of `χ(g)` for each `g ∈ K`. Finitely many interiors of the `N_g` cover
`χ(K)`; a continuous partition of unity `ρ_i` on `χ(K)` subordinate to them
(`PartitionOfUnity.exists_isSubordinate`) splits `f · (φ ∘ χ) = ∑_i f · ((φ ρ_i) ∘ χ)` on `G`
(both sides vanish off `K`, and `∑_i ρ_i = 1` on `χ(K)`). Each `φ ρ_i` is continuous, vanishes
outside `N_{g_i}` and is nonzero only on `tsupport φ`, so each summand integrates to `0`.
