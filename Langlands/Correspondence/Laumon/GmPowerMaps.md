# Power maps and extension of constants on the punctured line

Katz (1986) uses the `N`-th power map `[N] : 𝔾_m → 𝔾_m` ((1.1.1), p. 71) and, for a finite
extension `K'` of the base field `K`, the extension of constants `𝔾_m,K' → 𝔾_m,K` ((1.3.2),
p. 75) to test tameness and specialness of coverings of `𝔾_m`. The module
`Langlands.Correspondence.Laumon.GmPowerMaps` constructs these maps for the Library's
`𝔾_m = gmOpen k` (`Langlands.Correspondence.Laumon.TameCovers`), with integer exponents, and
proves that the power map of exponent `n ≥ 1` invertible in `k` and the extension of constants
along a finite separable extension are finite étale. The constructions use the description of
morphisms to `𝔾_m` in `Langlands.Correspondence.Laumon.GmUnitMaps`; finiteness and étaleness are
deduced from weil-conjectures's polynomial maps of the affine line and from base change.

## Statements

Let `k` be a field.

- `eq_isoOfEq_hom_comp_morphismRestrict`: let `f : X ⟶ Y` be a morphism of schemes, `V` an open of
  `Y` and `U` an open of `X` with `U = f ⁻¹ᵁ V`. A morphism `g : U ⟶ V` with
  `g ≫ V.ι = U.ι ≫ f` is the composite of the identification `U ≅ f ⁻¹ᵁ V`
  (`Scheme.isoOfEq`) and the restriction `f ∣_ V`.
- `gmUnit k`: the coordinate `gmCoordinate k` as a unit of `Γ(gmOpen k, ⊤)` (`gmUnit_val`).
- `gmZPow k m : gmOpen k ⟶ gmOpen k`, for `m : ℤ`: the morphism over `Spec k`
  (`gmZPow_comp_gmStructure`) pulling the coordinate back to its `m`-th power
  (`gmZPow_appTop_gmCoordinate`, `units_map_gmZPow_appTop`).
- `gmZPow_comp_gmZPow`: `gmZPow k m ≫ gmZPow k m' = gmZPow k (m * m')`.
- `gmZPow_one`: `gmZPow k 1` is the identity; `gmZPow_neg_one_isIso`: the inversion
  `gmZPow k (-1)` is an isomorphism.
- `polynomialMap_X_pow_appTop_lineCoordinate`: weil-conjectures's polynomial map
  `affineLine.polynomialMap (X ^ n)` of the affine line pulls `lineCoordinate k` back to its
  `n`-th power.
- `gmOpen_eq_polynomialMap_preimage`: for `n ≥ 1`, `gmOpen k` is the preimage of `gmOpen k` under
  `affineLine.polynomialMap (X ^ n)`.
- `gmZPow_natCast_ι`: for `n : ℕ`,
  `gmZPow k n ≫ (gmOpen k).ι = (gmOpen k).ι ≫ affineLine.polynomialMap (X ^ n)`.
- `isFinite_gmZPow_natCast`: for `n ≥ 1`, `gmZPow k n` is finite.
- `etale_gmZPow_natCast`: for `n ≥ 1` with `(n : k) ≠ 0`, `gmZPow k n` is étale.

Let `k'` be a field with an algebra structure over `k`.

- `gmConstantMap k k' : gmOpen k' ⟶ gmOpen k`: the morphism lying over
  `Spec k' ⟶ Spec k` (`gmConstantMap_comp_gmStructure`) and pulling the coordinate back to the
  coordinate (`gmConstantMap_appTop_gmCoordinate`).
- `gmConstantMap_ι`: it lies under the extension of constants
  `AffineSpace.map PUnit (Spec k' ⟶ Spec k)` of the affine line, and `gmOpen k'` is the preimage
  of `gmOpen k` under that map (`gmOpen_eq_map_preimage`).
- `isFinite_gmConstantMap`: if `k'` is finite over `k`, `gmConstantMap k k'` is finite.
- `etale_gmConstantMap`: if `k'` is finite and separable over `k`, `gmConstantMap k k'` is étale.

## Proofs

- `eq_isoOfEq_hom_comp_morphismRestrict`: after composition with the monomorphism `V.ι`, by
  `morphismRestrict_ι` and `Scheme.isoOfEq_hom_ι`.
- `gmZPow` is `gmUnitHom` for the structure morphism and the unit `gmUnit k ^ m`. The composition
  formula follows from `gm_hom_ext`: the pullback along `gmZPow k m` is a homomorphism of unit
  groups, so it sends `gmUnit k ^ m'` to `(gmUnit k ^ m) ^ m'`. `gmZPow_one` is `gm_hom_ext`
  again, and `gmZPow k (-1)` is its own inverse by the composition formula.
- `polynomialMap_X_pow_appTop_lineCoordinate`: by the definition of `affineLine.polynomialMap`
  through `affineLine.isoSpecPolynomial`, with `lineCoordinate_pullback_isoSpecPolynomial_inv`.
- `gmOpen_eq_polynomialMap_preimage`: the preimage of the basic open of the coordinate is the
  basic open of its `n`-th power, which is the same open for `n ≥ 1` (`Scheme.basicOpen_pow`).
- `gmZPow_natCast_ι`: by `AffineSpace.hom_ext`, comparing structure morphisms
  (`affineLine.polynomialMap_over`) and coordinates.
- `isFinite_gmZPow_natCast`: by the two previous lemmas and
  `eq_isoOfEq_hom_comp_morphismRestrict`, `gmZPow k n` is an isomorphism followed by the
  restriction over `gmOpen k` of the polynomial map, which is finite for the monic polynomial
  `X ^ n` of positive degree (`affineLine.isFinite_polynomialMap`); the restriction of a finite
  morphism to an open of the target is a base change, hence finite.
- `etale_gmZPow_natCast`: in the same way, with
  `affineLine.etale_morphismRestrict_polynomialMap`: the polynomial map is étale over an open
  whose preimage avoids the zeros of the derivative `n X ^ (n - 1)`. A point of `gmOpen k`
  corresponds to a prime of `k[X]` not containing `X`; if it contained `n X ^ (n - 1)` it would
  contain the unit `n` or the element `X`.
- `gmConstantMap` is `gmUnitHom` for the structure morphism of `gmOpen k'` followed by
  `Spec k' ⟶ Spec k` and the coordinate of `gmOpen k'`; `gmConstantMap_ι` is
  `AffineSpace.hom_ext` with `AffineSpace.map_over` and `AffineSpace.map_appTop_coord`, and
  `gmOpen_eq_map_preimage` is `Scheme.preimage_basicOpen_top` with the latter.
- `isFinite_gmConstantMap`, `etale_gmConstantMap`: `Spec k' ⟶ Spec k` is finite, and étale when
  `k'` is separable over `k` (`Algebra.FormallyEtale.of_isSeparable`, finite presentation
  following from finiteness over a field). The extension of constants of the affine line is a
  base change of it (`AffineSpace.isPullback_map`), and `gmConstantMap k k'` is an isomorphism
  followed by its restriction over `gmOpen k`.
