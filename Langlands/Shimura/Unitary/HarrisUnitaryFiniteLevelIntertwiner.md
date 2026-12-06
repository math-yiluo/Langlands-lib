# Finite-level localization in the Harris unitary model

Let `D : CentralSimpleUnitaryData E F A n` be a division datum with Harris signature charts `C`. Suppose the rational unitary group scheme `G₀ = D.rationalUnitaryGroupScheme` is connected reductive. The real matrix model is defined for all `n : ℕ`. For `n ≥ 1` its distinguished factor is `U(n−1,1)` with `K₁ = U(n−1) × U(1)`. It is noncompact for `n ≥ 2`. The other factors are `U(n)`, and for `n = 0` every factor is trivial.

For a representation `ρ` of the infinite adelic point group on a normed complex space `V` by bounded operators, `HarrisUnitaryFiniteLevelIntertwiner` bundles a discrete subgroup `Γ` of the Harris matrix group with compact left quotient, a `HarrisUnitaryQuotientL2` realization `L`, and a nonzero bounded `T : V →L[ℂ] Lp ℂ 2 L.measure`. The action intertwined by `T` is `ρ` composed with the inverse of `unitaryInfiniteChartContinuousEquiv` on the source, and `L.rightAction` on the target.

`exists_harrisUnitaryFiniteLevelIntertwiner` proves that this type is inhabited when given a nonzero bounded intertwiner `J` from `V` into the canonical adelic quotient's \(L^2\), using the restriction of the canonical right action to the infinite factor.

## Derivation

For the division datum the canonical rational subgroup equals the principal rational subgroup by `rationalUnitaryCanonicalRationalSubgroup`, so it is discrete. The canonical quotient is compact by `compactSpace_rationalUnitaryCanonicalQuotient`. Apply `exists_canonicalFiniteLevelRealIntertwiner` to `J` to obtain a discrete cocompact subgroup `Δ` of the infinite adelic point group and a finite right-invariant measure on its left quotient with a nonzero bounded intertwiner.

The infinite chart carries `Δ` to `Γ` and descends to a homeomorphism of their left quotients. The homeomorphism intertwines right translations by the corresponding group elements. It gives a finite right-invariant Borel measure on the Harris quotient by pushforward. This measure is nonzero because the localized intertwiner is nonzero. On the compact quotient it is regular, so `exists_pos_smul_eq_of_rightInvariant_quotient` shows it is a positive finite multiple of the compatible quotient measure used by `harrisUnitaryQuotientL2`. The latter measure is obtained using ambient Haar measure and subgroup counting measure.

`MeasureTransport.l2Equiv` gives a continuous linear equivalence because the measures agree up to that positive multiple. Composing the localized intertwiner with the inverse pullback gives `T` and preserves its nonvanishing. The almost-everywhere pullback formula and compatibility of the quotient chart with right translations give the intertwining identity for `T`.
