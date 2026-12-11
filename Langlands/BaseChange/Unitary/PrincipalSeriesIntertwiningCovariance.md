# Covariance of the spherical intertwining integral

Let `B` be Borel data `(M, U, P)` with level `K` and opposite unipotent subgroup
`Ū = B.opposite` of a locally compact nonarchimedean group `G`, satisfying the Iwasawa
condition `hB : B.IsIwasawa`. For a Weyl representative `n` let `U_n = U ∩ n Ū n⁻¹` be the
intertwining radical with its measure `radicalHaar n` (`U_n ∩ K` has volume one), and for an
unramified character `χ` let `φ_χ` be the spherical function, `φ_χ(p k) = δ_B^{1/2} χ(p)`.
Write `J(g) = ∫_{U_n} φ_χ(n⁻¹ x g) dx`.

## Subgroups and moduli

* `intertwiningRadical_eq_conjInter`: `U_n = conjInter U Ū n`.
* `le_normalizer_intertwiningRadical`: if `M` normalizes `Ū` then `M` normalizes `U_n`
  (from `le_normalizer_conjInter`, as `n` normalizes `M`).
* `radicalModulus hMop n` is the Haar modulus `δ_{U_n}` of the action `x ↦ m x m⁻¹` of `M` on
  `U_n` (`HaarModulus.closedRestrictCharacter`); `radicalModulus_eq` writes it with
  `conjInter`, through `closedRestrictCharacter_congr` (the modulus depends only on the
  subgroup).
* `integrable_comp_normalizerConj_symm_iff`: for a Haar measure on a closed subgroup `H` and
  `g` normalizing `H`, `x ↦ f(g⁻¹ x g)` is integrable if and only if `f` is. The pushforward of
  the measure under conjugation is a positive multiple of it
  (`HaarModulus.normalizerCharacter_smul_map`).

## The modulus identity

`halfModulus_leviConj_mul_radicalModulus`: under the hypotheses of
`modulus_mul_leviConj_eq_cellModulus_sq` (in `PrincipalSeriesCellModulus`: `U` unimodular,
`M` normalizing `Ū`, the cell decompositions `U = (U ∩ x U x⁻¹)(U ∩ x Ū x⁻¹)` and an
automorphism `θ` exchanging `U` and `Ū` and inverting `M`), for second countable Hausdorff
`G`,

`δ_B^{1/2}(n⁻¹ m n) · δ_{U_n}(m) = δ_B^{1/2}(m)` for `m ∈ M`.

Proof. Write `a = δ_B(m)`, `b = δ_B(n⁻¹ m n)`, `I = δ_{U ∩ n U n⁻¹}(m)` and
`V = δ_{U_n}(m)`. The cell identity gives `a b = I²` and the product decomposition
(`HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition`) gives `a = I V`. Since
`I ≠ 0`, `V b = I`, hence `a = b V²` and `√a = √b · V`.

## Covariance

With `sphericalIntegrand n χ g x = φ_χ(n⁻¹ x g)`:

* `sphericalIntegrand_mul_level`: `J` and its integrand are unchanged by `g ↦ g k`, `k ∈ K`.
* `sphericalIntegrand_mul_unipotent`, `sphericalIntegrand_unipotent`: let `N` be a subgroup
  with `n⁻¹ (x v x⁻¹) n ∈ U` for `x ∈ U_n` and `v ∈ N`, and let `U_n` be unimodular. For
  `v ∈ N` and `c ∈ U_n`, the integrand at `v c g` is the integrand at `g` translated on the
  right by `c`, because `n⁻¹ x v c g = (n⁻¹ x v x⁻¹ n) · n⁻¹ (x c) g` and `φ_χ` is invariant
  on the left under `U`. Right invariance of the measure (`isMulRightInvariant_levelHaarOn`)
  shows that integrability and the integral at `v c g` and at `g` agree.
* `sphericalIntegrand_torus_mul`, `sphericalIntegrand_torus`: let `M` normalize `Ū` and
  assume `δ_B^{1/2}(n⁻¹ m n) δ_{U_n}(m) = δ_B^{1/2}(m)` for all `m ∈ M`. From
  `n⁻¹ x m g = (n⁻¹ m n) · n⁻¹ (m⁻¹ x m) g`, the integrand at `m g` is
  `δ_B^{1/2} χ(n⁻¹ m n)` times the integrand at `g` composed with `x ↦ m⁻¹ x m`. That
  composition preserves integrability and multiplies the integral by `δ_{U_n}(m)`
  (`HaarModulus.integral_normalizerConj_symm`). With `(nχ)(m) = χ(n⁻¹ m n)`
  (`weylCharacter_mk`), integrability at `m g` and at `g` agree and
  `J(m g) = δ_B^{1/2}(m) (nχ)(m) J(g)`.

## Conclusion

`hasSphericalIntegral_of_covariant`: assume the modulus identity above, a subgroup `N` with
`U = N U_n` (every `u ∈ U` is `v c` with `v ∈ N`, `c ∈ U_n`) and the conjugation condition of
the unipotent step, `U_n` unimodular, and integrability of the integrand at `g = 1`. Then
`HasSphericalIntegral n χ (J(1))`: for every `g` the integral converges and
`J(g) = J(1) φ_{nχ}(g)`.

Proof. Write `g k = p = u m` with `k ∈ K` (Iwasawa) and `u ∈ U`, `m ∈ M`. The three steps
reduce integrability at `g` to integrability at `1`. They also show that `J` is right
`K`-invariant with `J(p g) = δ_B^{1/2}(nχ)(proj p) J(g)` for `p ∈ P`, so
`J = J(1) φ_{nχ}` by `eq_iwasawaFunction`.

In the intended application `n` represents a simple reflection, `U_n` is the corresponding
root subgroup and `N` is the unipotent radical of the corresponding minimal standard parabolic
subgroup; this is the reduction of the computation of the constant to the rank-one case in
Casselman, *The unramified principal series of p-adic groups I. The spherical function*,
Compositio Math. 40 (1980), §3.
