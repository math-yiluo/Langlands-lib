# Invertible complexes on a separably closed point: exclusion of the shifts

The module `Langlands.Correspondence.Laumon.GeometricPointInvertibleDegree` refines the
classification of invertible bounded constructible `ℚ̄_ℓ`-complexes on `Spec K`, for a separably
closed field `K` of characteristic `p ≠ ℓ`, proved in
`Langlands.Correspondence.Laumon.GeometricPointInvertible`. There, two bounded constructible
complexes with `P ⊗ P' ≅ 𝟙` are shown to be shifts `P ≅ 𝟙⟦m⟧`, `P' ≅ 𝟙⟦m'⟧` with `m + m' = 0`.
Here a hypothesis on morphisms from `𝟙⟦1⟧` forces `m = m' = 0`. The complexes live in the derived
category of `Mod_{Spec K}`, the module objects over the condensed ring `ℚ̄_ℓ` on the pro-étale
site of `Spec K`, and `𝟙` is the unit of that derived category.

A second part verifies the hypotheses for shifted compactly supported cohomology complexes
`Rf_! N⟦1⟧` on `Spec K`, where `Rf_!` is `rightDerivedLowerShriekOfCompactification` for a
compactification of `f : U ⟶ Spec K` and `N` is a module object on `U` placed in degree `0`.

## Origin

For a nontrivial Kummer character `χ` and a nontrivial additive character `ψ`, Laumon 1987,
Proposition (1.4.3.2)(i), p. 150 (after SGA 4½, *Sommes trig.*, (4.3)) states that
`H_c^i(𝔾_m ⊗ k̄, K_χ ⊗ Lψ)` vanishes for `i ≠ 1` and has rank one for `i = 1`. For the shifted
complex `P = RΓ_c(𝔾_m ⊗ k̄, K_χ ⊗ Lψ)[1]` this says that `P` is a line in degree `0`. Two facts
about `P` are of a general nature: compactly supported cohomology of a sheaf starts in degree
`0`, so `P` lies in degrees `≥ -1`; and a morphism `𝟙⟦1⟧ ⟶ P` is a class in `H_c⁰`, which
vanishes for a lisse sheaf on an affine curve. This module shows that these two facts, for `P`
and for a complex `P'` with `P ⊗ P' ≅ 𝟙`, give the conclusion. It contains no statement about
Kummer or Artin–Schreier lines.

## Definition

- `shiftZeroTensorUnitIsoSingleFunctorRegular ℓ K`, for a prime `ℓ` and any field `K`: the
  isomorphism `𝟙⟦0⟧ ≅ (DerivedCategory.singleFunctor _ 0).obj (Mod.regular _)` in the derived
  category of `Mod_{Spec K}`. It is the composite of `𝟙⟦0⟧ ≅ 𝟙` (`shiftFunctorZero`) with the inverse of
  `DerivedCategory.singleFunctorObjUnitIso`, which identifies the unit of `Mod_{Spec K}` placed
  in degree `0` with the unit of the derived category; the unit of `Mod_{Spec K}` is the regular
  module `Mod.regular`.

## Statements

In the namespace `AlgebraicGeometry.ProEtale.CondensedRing`, for a separably closed field `K`:

- `nonpos_of_iso_shift_tensorUnit_of_hom_eq_zero`: if `P ≅ 𝟙⟦m⟧`, `P` lies in cohomological
  degrees `≥ -1`, and every morphism `𝟙⟦1⟧ ⟶ P` is zero, then `m ≤ 0`.
- `nonempty_iso_singleFunctor_regular_of_tensor_iso_tensorUnit_of_hom_eq_zero`: assume moreover
  that `K` has prime characteristic different from `ℓ`. Let `P` and `P'` be bounded
  constructible, both in cohomological degrees `≥ -1`, such that every morphism from `𝟙⟦1⟧` to
  `P` and every morphism from `𝟙⟦1⟧` to `P'` is zero. If `P ⊗ P' ≅ 𝟙`, then `P` and `P'` are both
  isomorphic to the regular module `Mod.regular` placed in degree `0`.

For compactly supported cohomology:

- `isGE_rightDerivedLowerShriekOfCompactification_singleFunctor`: for a ring object `Λ` of
  condensed abelian groups (a monoid object, `[MonObj Λ]`; commutativity is not assumed), a
  compactification `c` of a morphism of schemes `f : X ⟶ Y` and a module object `N` over `Λ` on
  `X`, the complex
  `(rightDerivedLowerShriekOfCompactification Λ c).obj ((DerivedCategory.singleFunctor _ 0).obj N)`
  lies in cohomological degrees `≥ 0`.
- `eq_zero_of_shift_tensorUnit_hom_shift`, for any field `K`: if every morphism from the regular
  module placed in degree `0` to an object `X` of the derived category of `Mod_{Spec K}` is zero,
  then every morphism `𝟙⟦1⟧ ⟶ X⟦1⟧` is zero.
- `nonempty_iso_singleFunctor_regular_of_iso_shift_rightDerivedLowerShriek`: let `K` be separably
  closed of prime characteristic different from `ℓ`, let `c`, `c'` be compactifications of
  morphisms `f : U ⟶ Spec K`, `f' : U' ⟶ Spec K`, and let `N`, `N'` be module objects on `U`,
  `U'`. Let `P`, `P'` be bounded constructible with isomorphisms `P ≅ Rf_! N⟦1⟧` and
  `P' ≅ Rf'_! N'⟦1⟧`, where `N`, `N'` are placed in degree `0`. Assume that every morphism from
  the regular module in degree `0` to `Rf_! N` and to `Rf'_! N'` is zero. If `P ⊗ P' ≅ 𝟙`, then
  `P` and `P'` are both isomorphic to the regular module placed in degree `0`.

## Proofs

**The bound `m ≤ 0`.** Since `P ≅ 𝟙⟦m⟧` lies in degrees `≥ -1`,
`le_neg_of_iso_shift_tensorUnit_of_isGE` gives `-1 ≤ -m`, that is `m ≤ 1`. If `m` were `1`, the
inverse of the isomorphism `P ≅ 𝟙⟦1⟧` would be a morphism `𝟙⟦1⟧ ⟶ P`, hence zero, so the
identity of `𝟙⟦1⟧`, which factors through it, would be zero; this contradicts
`not_isZero_shift_tensorUnit`.

**The theorem.** By `exists_iso_shift_tensorUnit_of_tensor_iso`, applied with `𝟙 ≅ 𝟙⟦0⟧`, there
are integers `m`, `m'` with `m + m' = 0`, `P ≅ 𝟙⟦m⟧` and `P' ≅ 𝟙⟦m'⟧`. The bound gives `m ≤ 0`
and `m' ≤ 0`, so `m = m' = 0`. Finally `𝟙⟦0⟧ ≅ 𝟙`, and `𝟙` is the unit of `Mod_{Spec K}` in
degree `0`, which is the regular module: this is `shiftZeroTensorUnitIsoSingleFunctorRegular`.

**Degrees of `Rf_! N`.** For a compactification `c`, consisting of an open immersion `c.i`
followed by a proper morphism `c.g`, the functor `rightDerivedLowerShriekOfCompactification Λ c`
is the extension by zero along `c.i`, which is exact, followed by the right derived functor of
the pushforward `lowerStar Λ c.g`. The extension by zero commutes with placing a module in
degree `0` (`Functor.mapDerivedCategorySingleFunctor`), and the right derived functor of a
functor sends an object placed in degree `0` to a complex in degrees `≥ 0`
(`Functor.isGE_rightDerivedFunctor_obj_singleFunctor`).

**Morphisms from `𝟙⟦1⟧`.** The shift functor is full, so a morphism `𝟙⟦1⟧ ⟶ X⟦1⟧` is the shift
of a morphism `g : 𝟙 ⟶ X`. Composing `g` with the isomorphism
`DerivedCategory.singleFunctorObjUnitIso` from the regular module in degree `0` to `𝟙` gives a
morphism that is zero by hypothesis, so `g = 0`.

**The theorem for `Rf_! N⟦1⟧`.** By the first step `Rf_! N` lies in degrees `≥ 0`, so its shift
by `1` lies in degrees `≥ -1`, and so does `P`, which is isomorphic to it; likewise for `P'`.
A morphism `𝟙⟦1⟧ ⟶ P` composed with the isomorphism `P ≅ Rf_! N⟦1⟧` is zero by the second step,
so it is zero; likewise for `P'`. The theorem
`nonempty_iso_singleFunctor_regular_of_tensor_iso_tensorUnit_of_hom_eq_zero` applies.
