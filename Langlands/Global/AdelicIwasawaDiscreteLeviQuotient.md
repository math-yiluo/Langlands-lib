# Iwasawa integration on the quotient by a discrete subgroup with a smaller Levi part

Module `Langlands.Global.AdelicIwasawaDiscreteLeviQuotient`, namespace
`Langlands.Global.AdelicGroupPoints.ParabolicIwasawaMeasure`.

## Purpose

Let `P = M U` be a parabolic subgroup of `G` over a number field `F`, with `p : P → G`,
`l : M → P`, `iU : U → P`, let `N` be the adelic points of the unipotent radical in `G(𝔸)`, `K` a
compact subgroup of `G(𝔸)`, and `μ_M` a Haar measure of `M(𝔸)` compatible with the Haar measure of
`G(𝔸)` for the Iwasawa decomposition (`IsIwasawaCompatibleMeasure`):
`∫_G f = ∫_K ∫_M ∫_U δ_P(m)⁻¹ f(u m k) du dμ_M(m) dk`. The module
`Langlands.Global.AdelicAdjunctionIwasawaMeasure` writes the quotient measure of `Γ \ G(𝔸)` in
these coordinates for the discrete subgroups `Γ ⊆ P(F)` that contain `M(F)`
(`map_iwasawaDiscreteProduct`, after Mœglin–Waldspurger, *Spectral decomposition and Eisenstein
series*, 1995, II.1.8, pp.93–94). The factorization of the regularized integral `I_Q` through the
Levi integral (Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
series*, 2011, §7, p.324) integrates over `R(F) \ G(𝔸)¹` in the Iwasawa coordinates of a
parabolic subgroup `Q ⊇ R`; there the Levi part of `Γ = R(F)` is `(R ∩ M_Q)(F)`, a subgroup of
`M_Q(F)` that is proper unless `R = Q`. This module proves the formula for such subgroups, the
case `R = Q` included.

## Reproduced lemmas

The proof of `map_iwasawaDiscreteProduct` uses lemmas that are private to
`Langlands.Global.AdelicAdjunctionIwasawaMeasure`. They are reproduced here, with the same
proofs, as private lemmas: the Levi projection is a retraction of `l` with kernel the adelic
radical (`proj_inclM'`, `proj_eq_one_iff'`); left translation by a rational point of `M`
preserves `δ_P(m)⁻¹ dμ_M(m)` (`measurePreserving_inverseModulus_mul_left'`); conjugation by a
rational point of `P` preserves the normalized Haar measure of `N`
(`measurePreserving_radicalConj'`); and left translation by a rational point of `P` preserves the
measure of `P(𝔸)` in the coordinates `N × M(𝔸)`
(`measurePreserving_parabolicMeasure_rational_mul'`).

## Results

* `map_iwasawaDiscreteProduct_of_leviSubgroup`. Let `Γ` be a subgroup of `G(F)` contained in the
  image of `P(𝔸)`, and `Γ_M` a discrete subgroup of `M(𝔸)` such that the image of `Γ_M` lies in
  `Γ` and the Levi projection of every element of `Γ` lies in `Γ_M`. Let `Δ` be the intersection
  of `Γ` with `N`. Then the quotient of the Haar measure on `Γ \ G(𝔸)` is the image under
  `(n, m, k) ↦ Γ n m k` of the product of the normalized Haar measure of `N` restricted to the
  chosen fundamental domain of `Δ`, the measure `δ_P(m)⁻¹ dμ_M(m)` restricted to the chosen
  fundamental domain of `Γ_M` in `M(𝔸)`, and the Haar probability measure of `K`.
  Proof: as for `map_iwasawaDiscreteProduct`. The product of the two fundamental domains is a
  strict fundamental domain of the preimage of `Γ` in `P(𝔸)`
  (`LeftCosetSpace.Semidirect.productFundamentalDomain_unique`, which allows any `Γ_M`), the
  measure of `P(𝔸)` is invariant under this preimage, the Haar measure of `G(𝔸)` is the image of
  the product measure (`map_iwasawaProduct`), and
  `LeftCosetSpace.discreteQuotientMeasure_map_mul_prod` gives the quotient measure.
* `integrable_integral_quotient_iff_levi`. Suppose moreover that `Γ_M ⊆ M(F)` and that the chosen
  fundamental domain of `Δ` in `N` has mass one for the normalized Haar measure. Let `f` be a
  measurable function on `G(𝔸)`, left invariant under `Γ` and under `N`. Then
  `q ↦ f(q)` is integrable on `Γ \ G(𝔸)` for the quotient of the Haar measure if and only if
  `(k, m) ↦ δ_P(m)⁻¹ f(m k)` is integrable on `K × Γ_M \ M(𝔸)` for the product of the Haar
  probability measure of `K` and the quotient of `μ_M`, and

  `∫_{Γ \ G(𝔸)} f = ∫_K ∫_{Γ_M \ M(𝔸)} δ_P(m)⁻¹ f(m k) dm dk`.

  Proof: by the previous theorem the quotient measure is the image of the product measure with
  the density `δ_P(m)⁻¹`. The projection `(n, m, k) ↦ (k, Γ_M m)` carries the product measure
  without the density to the product of the Haar probability measure of `K` and the quotient of
  `μ_M`, because the first factor has mass one. The integrand `δ_P(m)⁻¹ f(n m k)` does not depend
  on `n` and is left invariant under `Γ_M` in `m`, so
  `integrable_integral_of_weighted_pushforwards` (module
  `Langlands.Global.LeftCosetCompactFactorUnfolding`) compares the two integrals.
