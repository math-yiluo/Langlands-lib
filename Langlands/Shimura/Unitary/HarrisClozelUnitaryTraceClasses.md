# The classes of the unitary trace formula in unitary coordinates

## Setting

`D : CentralSimpleUnitaryData E F A n` is a CM datum. `E` is a totally real number field and `F` a totally complex quadratic extension of `E`. `A` is an `F`-algebra with the involution `D.involution` of the second kind. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is the rational unitary group, a group scheme over `ℚ`. Three groups of points enter:
- its adelic points `H₀`;
- the norm-one subgroup `N₀ = normOneSubgroup ℚ G₀`;
- the principal norm-one subgroup `Γ₀ = rationalNormOneSubgroup ℚ G₀`, the image of the rational points.

The compact trace formula of `G₀`, `rationalUnitaryCanonicalTraceExpansion` in `HarrisClozelCompactTraceFormulas`, is stated on `N₀` with the lattice `Γ₀`. Its class representatives are elements of `Γ₀`, with the properties of `ContributingTwistedClasses` for the identity twist. This module rewrites those properties in terms of `A` and `𝔸_E ⊗_E A`, using the coordinates `unitaryAdelicEquiv` and `unitaryRationalEquiv` of `HarrisClozelUnitaryAdelicCoordinates`.

## Coordinates

- `rationalNormOne_injective`: the map from rational points to principal norm-one points is injective. The adelic coordinates of the image of a rational point `q` are `1 ⊗ g`, where `g` is the rational coordinate of `q` (`unitaryAdelicEquiv_rational`). The map `g ↦ 1 ⊗ g` from `Aˣ` is injective, because `E → 𝔸_E` is injective and `A` is flat over the field `E`.
- `rationalNormOneEquiv D : Γ₀ ≃* D.involution.unitary` identifies the principal norm-one points with the unitary units of `A`. It is the inverse of the isomorphism of the rational points onto their image, followed by `unitaryRationalEquiv`.
- `unitaryNormOneEquiv D hdiv hG₀ : N₀ ≃* (D.involution.baseChange 𝔸_E).unitary` holds for a division datum (`hdiv`) whose unitary group is connected reductive (`hG₀`). The norm-one subgroup is then the whole adelic group (`rationalUnitaryNormOneSubgroup_eq_top`), followed by `unitaryAdelicEquiv`. `unitaryNormOneEquiv_apply` records its value.
- `unitaryNormOneEquiv_rational`: for `p ∈ Γ₀`, the adelic coordinates of `p` are `1 ⊗ g` with `g = rationalNormOneEquiv D p`.

## Conjugacy and contribution

- `isTwistedConjugate_rationalNormOne_iff`: two elements `p, p'` of `Γ₀` are conjugate under `Γ₀` (identity twist) exactly when their coordinates are conjugate under the unitary group of `A`. Both directions transport the conjugating element by `rationalNormOneEquiv`.
- `IsUnitaryContributing D hdiv hG₀ f u`, for a function `f` on `N₀` and a unit `u` of `𝔸_E ⊗_E A`, says the following. For some adelic unitary unit `v`, the conjugate `v⁻¹ u v` is unitary, and `f` does not vanish at the norm-one point with coordinates `v⁻¹ u v`.
- `IsUnitaryContributing.of_isTwistedConjugate`: the condition is invariant under conjugation by adelic unitary units. If `u' = c⁻¹ u c`, replace `v` by `c⁻¹ v`.
- `exists_ne_zero_iff_isUnitaryContributing`: for `p ∈ Γ₀`, `f` is nonzero at some conjugate `x⁻¹ p x` (`x ∈ N₀`) exactly when `1 ⊗ g` is contributing, where `g = rationalNormOneEquiv D p`. The coordinates of `x⁻¹ p x` are `v⁻¹ (1 ⊗ g) v`, with `v` the coordinates of `x`.

With these statements, the fields `distinct`, `contributes` and `covers` of the class representatives of the unitary trace formula become statements about a family of unitary units of `A`, the coordinates of the representatives, and the conjugation-invariant condition `IsUnitaryContributing` for the test function.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3), printed p. 121, writes the elliptic part of the trace formula of the unitary group as a sum over rational conjugacy classes of orbital integrals over the adelic group. This module translates the classes and the nonvanishing condition of the Library's compact trace formula for `G₀` into the coordinates of `A` and `𝔸_E ⊗_E A`. It contains no measures, volumes or orbital integrals.
