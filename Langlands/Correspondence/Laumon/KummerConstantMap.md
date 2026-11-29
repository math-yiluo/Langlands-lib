# The Kummer and constant-extension cover of the punctured line and its end

In the proof of his Main Theorem (1.4.1), Katz (1986), p. 77, fixes an integer `N ≥ 1` invertible
in the base field `K` and a finite Galois extension `K'` of `K` containing the `N`-th roots of
unity. Two inverse images are used. The coverings of `𝔾_m` over `K` are pulled back along the
composite `𝔾_m,K' → 𝔾_m,K' → 𝔾_m,K` of the `N`-th power map and the extension of constants. The
coverings of the punctured formal neighbourhood `Spec K((T⁻¹))` of infinity are pulled back along
the map `Spec K'((T'⁻¹)) → Spec K((T⁻¹))` induced by the inclusion of the constants and
`T⁻¹ ↦ (T'⁻¹) ^ N`. The inverse images are compared with coverings of `𝔸¹_{K'}` and of
`Spec K'((T'⁻¹))` by Proposition (1.4.2), p. 79.

The module `Langlands.Correspondence.Laumon.KummerConstantMap` constructs both maps for fields
`k ⊆ k'`, an exponent `n : ℕ` and an end `e` of the Library
(`Langlands.Correspondence.Laumon.Traits`), and proves that they are compatible. The first map,
`kummerConstantMap k k' n e : 𝔾_m,k' → 𝔾_m,k`, is defined for every `n`: the coordinate `x` of
`𝔾_m,k` pulls back to `x' ^ (-ε n)`, where `x'` is the coordinate of `𝔾_m,k'` and
`ε = e.coordinateExponent` is `1` at `0, 0'` and `-1` at `∞, ∞'`. So at `∞, ∞'` the map is Katz's
composite, and at `0, 0'` it is that composite preceded by the inversion of `𝔾_m,k'`. For `n > 0`
this normalization, derived from Katz's for the end `∞`, makes the point at infinity of the
compactification of `𝔾_m,k'` map to the end `e` of `𝔾_m,k`, for every `e`. (For `n = 0` the
coordinate pulls back to `1` and there is no such statement.) The punctured formal neighbourhood
of infinity of `𝔾_m,k'` is `Spec k'((u))` with `x' ↦ u⁻¹`. For `n ≠ 0` the second map is given
by the homomorphism `endKummerMap k k' n` from the end field `endField k` (the henselian field
that replaces `K((T⁻¹))` in the Library, with `x ↦ t ^ ε`) to `k'((u))`, extending the constants
and sending the uniformizer `t` to `u ^ n`.

## Statements

Let `k`, `k'` be fields in the same universe with an algebra structure of `k'` over `k`, `n : ℕ`
and `e` an end.

- `kummerConstantMap k k' n e : gmOpen k' ⟶ gmOpen k`: the composite of `gmZPow k' (-ε * n)` and
  `gmConstantMap k k'` (`Langlands.Correspondence.Laumon.GmPowerMaps`). It lies over
  `Spec k' ⟶ Spec k` (`kummerConstantMap_comp_gmStructure`) and pulls `gmCoordinate k` back to
  `gmUnit k' ^ (-ε * n)` (`kummerConstantMap_appTop_gmCoordinate`).
- `isIso_gmZPow_neg_coordinateExponent`: `gmZPow k (-ε)` is an isomorphism.
- `isFinite_kummerConstantMap`, `etale_kummerConstantMap`: if `n` is not zero in `k'` and `k'` is
  finite and separable over `k`, then `kummerConstantMap k k' n e` is finite and étale.
- `laurentUnit k'`: the variable `u`, the series `HahnSeries.single 1 1`, as a unit of
  `LaurentSeries k'`, with inverse `HahnSeries.single (-1) 1` (`laurentUnit_val`,
  `laurentUnit_inv_val`).
- `laurentLoc k' : Spec (LaurentSeries k') ⟶ gmOpen k'`: the morphism `gmSpecHom` attached to the
  constants `HahnSeries.C` and the unit `u⁻¹`.
- `laurentLoc_ι_isoSpecPolynomial_hom`: the composite of `laurentLoc k'`, the inclusion
  `(gmOpen k').ι` and `affineLine.isoSpecPolynomial k' : 𝔸¹_{k'} ≅ Spec k'[X]` is `Spec` of
  `artinSchreierLaurentHom k'` (`Langlands.Correspondence.Laumon.ArtinSchreierComparison`), the
  ring homomorphism `k'[T] → k'((T⁻¹))` of Katz's Proposition (1.4.2).

Assume moreover `n ≠ 0`.

- `laurentKummerMap k k' n : LaurentSeries k →+* LaurentSeries k'`: the ring homomorphism
  `∑ aᵢ tⁱ ↦ ∑ aᵢ u ^ (n i)`, with the coefficients mapped to `k'`; it sends
  `HahnSeries.single i c` to `HahnSeries.single (n * i) (algebraMap k k' c)` (`laurentKummerMap_single`).
- `endKummerMap k k' n : endField k →+* LaurentSeries k'`: its restriction to the end field. It
  sends a constant `c` to the constant series (`endKummerMap_constant`) and the uniformizer
  `endUniformizer k e` to `u ^ n` (`endKummerMap_endUniformizer`).
- `endLineCoordinate_ne_zero`, `endLineUnit k e`: the element `t ^ ε` of the end field is not
  zero, and `endLineUnit k e` is the corresponding unit.
- `puncturedEndToGm_eq_gmSpecHom`: `puncturedEndToGm k e` is `gmSpecHom` of the constants
  `k → endField k` and `endLineUnit k e`.
- `laurentLoc_comp_kummerConstantMap_eq` (for every `n`):
  `laurentLoc k' ≫ kummerConstantMap k k' n e` is `gmSpecHom` of the constants
  `k → k' → LaurentSeries k'` and the unit `u ^ (ε * n)`.
- `laurentLoc_comp_kummerConstantMap`: the square
  `laurentLoc k' ≫ kummerConstantMap k k' n e = Spec (endKummerMap k k' n) ≫ puncturedEndToGm k e`
  commutes.
- `exists_ringHom_algebraicClosure_extending`: for fields `K`, `Ω`, `Λ` in the same universe
  with `Ω` algebraic over `K` and a ring homomorphism `j : K →+* Λ`, there is a ring homomorphism
  `ψ : AlgebraicClosure Ω →+* AlgebraicClosure Λ` with `ψ (a) = j a` for `a : K` (through the
  algebra maps).
- `exists_endClosureLaurentMap`, `endClosureLaurentMap k k' n`,
  `endClosureLaurentMap_algebraMap`: a chosen ring homomorphism
  `AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (LaurentSeries k')` extending
  `endKummerMap k k' n`.
- `laurentPoint k'`: the geometric point `Spec (AlgebraicClosure (LaurentSeries k')) ⟶
  Spec (LaurentSeries k')`.
- `laurentPoint_comp_specMap_endKummerMap`: `laurentPoint k' ≫ Spec (endKummerMap k k' n)` is
  `Spec (endClosureLaurentMap k k' n) ≫ fieldGeometricPoint (endField k) (endGenericClosure k)`.
- `laurentPoint_comp_laurentLoc_comp_kummerConstantMap`:
  `(laurentPoint k' ≫ laurentLoc k') ≫ kummerConstantMap k k' n e` is
  `Spec (endClosureLaurentMap k k' n) ≫ gmEndPoint k e`: the geometric point of `𝔾_m,k'` over the
  Laurent series field lies over the geometric point of `𝔾_m,k` at the end `e`, extended along
  the homomorphism of algebraically closed fields.

## Proofs

- `kummerConstantMap`: the two formulas follow from those of `gmZPow` and `gmConstantMap`.
- `isIso_gmZPow_neg_coordinateExponent`: by cases on `e`; the exponent `-ε` is `-1`
  (`gmZPow_neg_one_isIso`) or `1` (`gmZPow_one`).
- `isFinite_kummerConstantMap`, `etale_kummerConstantMap`: by `gmZPow_comp_gmZPow`, the map is
  the composite of `gmZPow k' n`, the isomorphism `gmZPow k' (-ε)` and `gmConstantMap k k'`;
  `n ≥ 1` because `n ≠ 0` in `k'`, so the first is finite étale (`isFinite_gmZPow_natCast`,
  `etale_gmZPow_natCast`), and so is the last.
- `laurentLoc_ι_isoSpecPolynomial_hom`: after composition with the inverse isomorphism, by
  `AffineSpace.hom_ext`: both morphisms to `𝔸¹_{k'}` lie over `Spec` of the constants
  `k' → LaurentSeries k'` and pull the coordinate back to `HahnSeries.single (-1) 1`
  (`lineCoordinate_pullback_isoSpecPolynomial_inv`, `gmSpecHom_appTop_gmCoordinate`).
- `laurentKummerMap` is the composite of the coefficientwise map `HahnSeries.map` and Mathlib's
  `HahnSeries.embDomainRingHom` along multiplication by `n` on `ℤ`, which is injective and
  order-reflecting for `n ≠ 0`. The lemmas on `endKummerMap` use that a constant of the end field
  is the series `HahnSeries.C c` and the uniformizer is `HahnSeries.single 1 1`
  (`algebraMap_ratFunc_algebraMap`, `algebraMap_ratFunc_X`).
- `puncturedEndToGm_eq_gmSpecHom`: by `gm_hom_ext` with `puncturedEndToGm_comp_gmStructure` and
  `puncturedEndToGm_appTop_gmCoordinate`.
- `laurentLoc_comp_kummerConstantMap_eq`: by `gm_hom_ext`; the pullback along `laurentLoc k'` is
  a homomorphism of unit groups sending `gmUnit k'` to `u⁻¹`, hence `gmUnit k' ^ (-ε * n)` to
  `u ^ (ε * n)`.
- `laurentLoc_comp_kummerConstantMap`: by the two previous lemmas and `specMap_comp_gmSpecHom`,
  both sides are `gmSpecHom` of the same data: `endKummerMap` sends the constants to the
  constants and `t ^ ε` to `(u ^ n) ^ ε`.
- `exists_ringHom_algebraicClosure_extending`: `AlgebraicClosure Ω` is algebraic over `K`, and
  Mathlib's `IsAlgClosed.lift` gives a `K`-algebra homomorphism to `AlgebraicClosure Λ`, a
  `K`-algebra through `j`.
- `laurentPoint_comp_specMap_endKummerMap`: both sides are `Spec` of ring homomorphisms
  `endField k → AlgebraicClosure (LaurentSeries k')`, equal by
  `endClosureLaurentMap_algebraMap`; the last statement combines it with
  `laurentLoc_comp_kummerConstantMap`.
