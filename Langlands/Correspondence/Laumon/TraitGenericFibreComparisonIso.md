# The geometric generic fibre comparison on the origin trait is invertible

Module `Langlands.Correspondence.Laumon.TraitGenericFibreComparisonIso`, namespace
`Langlands.Henniart.Laumon`. Everything in the module is proved.

## Main result

Let `k` be a finite field, `T` the origin trait `endTrait k FourierEnd.zero` with punctured trait
`η` and open immersion `j : η ⟶ T`, and let `Λ` be a commutative condensed coefficient ring (a
commutative monoid object in sheaves of abelian groups on profinite sets). The module
`Langlands.Correspondence.Laumon.TraitSpecialization` defines, for a complex `D` on `η`, the
comparison

`traitGenericFibreComparison Λ D : RΓ(η̄, D) ⟶ (Ψ_id(Dj_! D))_x`

from derived coefficient sections of `D` on the geometric generic fibre to the stalk, at the
rational closed point `x = traitStrictClosedPoint`, of the identity-chart nearby cycles of the
extension by zero `Dj_! D`.

- `isIso_traitGenericFibreComparison`: for every complex `D` on `η`, this comparison is an
  isomorphism. No boundedness or constructibility is needed, and `Λ` is arbitrary.

This is the first conjunct of `IsTraitGenericFibreComparison D`. The second conjunct, equivariance
for `Gal(endGenericClosure k/endField k)`, is not treated in this module.

The mathematical content is that the identity chart of `T` over the strict trait is the spectrum
of the strictly henselian local ring `endStrictRing k`. Derived sections of a complex on it are
therefore its derived stalk at the closed point. For a complex `B` on `T`, `Ψ_id(B)` is
`Li^* Rj_* P` with `P = Lε^* B^nr` on the geometric generic fibre, so its stalk at `x` is derived
sections of `P`. For `B = Dj_! D` these are `RΓ(η̄, D)`.

## Structure of the proof

`traitGenericFibreComparison Λ D` is `RΓ` (derived coefficient sections over `Spec ℤ`) applied to
the composite of

1. the derived direct image of `traitGenericFibreUnit Λ D`, invertible by
   `isIso_traitGenericFibreUnit` (module `Langlands.Correspondence.Laumon.TraitSpecializationLocalization`), and
2. `traitNearbySectionsRestriction Λ (Dj_! D)`. This is a composite of `eqToHom` transports,
   composition isomorphisms of derived direct images, and the derived direct image to `Spec ℤ` of
   the unit of the derived adjunction `L(x ≫ i)^* ⊣ R(x ≫ i)_*` on the chart total space at
   `Rj_* P`.

So the theorem reduces to the invertibility of derived sections of that unit, which holds for every
complex `F` on the chart total space
(`isIso_rightDerivedCoefficientSections_traitStrictClosedPoint_unit`). It is proved in two steps.

### Underived step

`isIso_coefficientSections_traitStrictClosedPoint_unit`: for every module object `M` on the chart
total space, coefficient sections invert the unit of `(x ≫ i)^* ⊣ (x ≫ i)_*` at `M`. The input is
`isIso_coefficientSections_unit` (module
`Langlands.Correspondence.Laumon.StrictlyHenselianProEtaleSections`). For a strictly henselian
local ring `A`, an algebraically closed field `F` and a morphism `Spec F ⟶ Spec A` hitting the
closed point, it says that coefficient sections over `Spec A` invert the unit of pullback and
direct image. The chart is not literally `Spec (endStrictRing k)` and the closed point is not
literally a spectrum of an algebraically closed field, so the result is transported:

- `isIso_coefficientSections_unit_of_comp`: let `φ : X ⟶ Y` be an open immersion and
  `s = t ≫ φ`. If sections over `Y` invert the unit for `s`, sections over `X` invert the unit for
  `t`. The counit `φ^* φ_* ⟶ 𝟭` is invertible
  (`isIso_upperStarLowerStarAdjunction_counit_of_isOpenImmersion`, weil-conjectures). So by the triangle identity
  the unit of `φ^* ⊣ φ_*` is invertible at `φ_* M`. The unit for `s` is conjugate to the unit of
  the composite adjunction through `upperStarComp` (Mathlib's `unit_conjugateEquiv`), and that unit
  factors as the unit for `φ` followed by `φ_*` of the unit for `t` (`Adjunction.comp_unit_app`).
  Sections of a direct image along `φ` are sections over `X` (`lowerStarCompCoefficientSectionsIso`).
  Finally naturality along the invertible counit at `M` moves the statement from `φ^* φ_* M` to `M`.
- `upperStarEquivalenceOfIsIso`: pullback of module objects along an isomorphism `g` of schemes is
  an equivalence, with inverse pullback along `inv g`. Its unit and counit are built from
  `upperStarId`, `upperStarCongr` and `upperStarComp`. Hence
  `isIso_upperStarLowerStarAdjunction_unit_of_isIso`: for an isomorphism `g` the unit of
  `g^* ⊣ g_*` is invertible, since the left adjoint is fully faithful.
- `isIso_coefficientSections_unit_of_isIso_comp`: for an isomorphism `ψ : V' ⟶ V`, if sections
  over `Y` invert the unit for `ψ ≫ s`, they invert the unit for `s`. The proof is the same
  conjugation argument, with the unit for `ψ` invertible.
- `isIso_coefficientSections_unit_of_strictlyHenselianChart` combines the two transports. Let `A`
  be strictly henselian local, `F` algebraically closed, `ψ : Spec F ⟶ V` an isomorphism,
  `t : V ⟶ X`, and `φ : X ⟶ Spec A` an open immersion with `ψ ≫ t ≫ φ` hitting the closed point.
  Then sections over `X` invert the unit for `t`.

It is applied with `X` the chart total space, `t = x ≫ i`, and `φ` the isomorphism
`finiteFourierTargetChartIso k` to the strict target trait `Spec (endStrictRing k)`
(module `Langlands.Correspondence.Laumon.FourierFiniteGenericPoint`). Here `F = endConstants k`,
algebraically closed for finite `k` (`isAlgClosed_endConstants`), and `ψ` is the spectrum of the
inverse of `strictConstantsResidueEquiv k`, the identification of the constants with the residue
ring. Then `finiteFourierTargetPoint_comp_chartIso` identifies `ψ ≫ (x ≫ i) ≫ φ` with
`fourierStrictClosedPoint k`. `fourierStrictClosedPoint_closedPoint` shows that this point hits
the closed point, using its description as a spectrum of a local homomorphism
(`fourierStrictClosedPoint_eq`, `isLocalHom_strictConstantsResidueEquiv_symm_comp`).

The combined lemma has its conclusion over the chart total space `X`, and the ring `A` appears
only in its hypotheses. Its application at `A = endStrictRing k` therefore never compares a
statement about `Spec (.of (endStrictRing k))` with one about the strict target trait
`endStrictTrait k`, a comparison that is expensive for the kernel.

### Derived step

- `isIso_rightDerivedCoefficientSections_map_derivedUnit`: for any `t : V ⟶ X` such that the
  regular module object on `V` is projective, the underived statement for `t` implies that derived
  coefficient sections over `X` invert the unit of the derived adjunction
  `derivedUpperStarLowerStarAdjunction Λ t` at every complex. This is
  `Langlands.DerivedUnit.isIso_rightDerivedFunctor_map_derivedUnit` (module
  `Langlands.CategoryTheory.RightDerivedUnitIsIso`) for `g = t_*` and `G` coefficient sections over
  `X`. The factorization of the derived unit is `derivedUpperStarLowerStarAdjunction_unit_fac`
  (module `Langlands.Correspondence.Laumon.ChartSpecializationCone`). `t_*` followed by coefficient
  sections over `X` is coefficient sections over `V` (`lowerStarCompCoefficientSectionsIso`),
  which preserves quasi-isomorphisms because the regular module is projective.
- `projective_regular_of_isField`: on the spectrum of a separably closed field the regular module
  object is projective. The ring is given with a field structure obtained from `IsField`, as for
  the residue ring `strictResidueRing k` (`isField_strictResidueRing`,
  `isSepClosed_strictResidueRing`), and the lemma reduces to the instance
  `projective_regular_of_isSepClosed` of weil-conjectures.
- `isIso_specZCoefficientSections_traitStrictClosedPoint_unit`: the same invertibility after
  derived direct image to `Spec ℤ`, by `rightDerivedLowerStarCompCoefficientSectionsIso`.
- `isIso_coefficientSections_traitNearbySectionsRestriction`: derived sections over `Spec ℤ`
  invert `traitNearbySectionsRestriction Λ B` for every complex `B` on `T`. The remaining factors
  are isomorphisms.

## Auxiliary lemmas

The section `Generic` contains elementary facts about isomorphisms in categories:
`isIso_iff_of_comm_sq` (in a commutative square with invertible vertical arrows, the top
arrow is invertible exactly when the bottom one is), and `isIso_map_left_of_isIso_map_comp`,
`isIso_map_right_of_isIso_map_comp`, `isIso_map_comp_of_isIso_map`,
`isIso_map_comp_of_isIso_left`, `isIso_map_eqToHom_comp_comp`, `isIso_map_comp_comp_comp` (a
functor inverts a composite according to which factors it inverts). They are stated separately so
that the derived-category proofs above never rewrite inside large terms.

## Origin

The identification of the stalk of nearby cycles at a geometric special point with the
cohomology of the geometric generic fibre is used in Fu, *A Thom–Sebastiani theorem in
characteristic p* (2014), Lemma 4.1, printed p. 112. The underlying fact is that over a strictly
henselian local scheme, derived sections are the derived stalk at the closed point. In the
Library its underived form for condensed coefficients is `isIso_coefficientSections_unit`. This
module derives it, transports it to the identity chart of the origin trait over a finite field,
and composes it with the invertible `traitGenericFibreUnit`.
