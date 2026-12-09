# Artinian lifting of rational Harris classes without the division hypothesis

This module proves the Artinian lifting property of the full rational Harris moduli presheaf
for an arbitrary central simple algebra `A` with unitary involution over the CM field `F`.
The Library's division-case results (`DivisionCMPolarizedActionArtinianLiftingStatement`,
`divisionCMPolarizedActionArtinianLifting_of_cohomology`,
`DivisionCMArtinianLiftingReductionStatement`) carry the hypothesis `D.IsDivision`, and
their arguments never use it. The module restates and reproves those arguments without
the hypothesis. It needs neither a division algebra nor a small level.

## Statement

`CMPolarizedActionArtinianLiftingStatement D C ...` is the body of
`DivisionCMPolarizedActionArtinianLiftingStatement` without `D.IsDivision`. Let
`φ : R' → R` be a surjection of local Artinian rings whose kernel is killed by the maximal
ideal of `R'`, let `β : Spec R' ⟶ Spec F`, and write `b = Spec φ`. Let `Y` be a positive
polarized rational action over `Spec R` satisfying the Harris–Taylor determinant and
dimension condition for `b ≫ β`. Then there is a positive polarized rational action `X`
over `Spec R'` with an isomorphism `e` from the pullback of its action along `b` to the
action of `Y`, such that `e` is an equivariant rational isometry of the polarizations
(`PositivePolarizedActionIsometricReduction`).

## Proofs

- `cmPolarizedActionArtinianLifting_of_cohomology` derives the statement from the lifting
  theorem for abelian schemes (`AbelianArtinianLiftingStatement`) and the filtered de Rham
  comparison (`ArtinianPolarizationCohomologyStatement`). Its proof follows
  `divisionCMPolarizedActionArtinianLifting_of_cohomology` step by step. The map to
  `Spec F` gives `R'` a rational algebra structure, and a finite rational basis of `A` gives
  the integral lifting equations. Then the module lifts the underlying abelian scheme,
  moves the polarized action to the quotient abelian scheme, and lifts the integral
  polarization and the integral multiples of the basis simultaneously. The polarized
  assembly gives positivity, the action and the multiplier-one equation. This is the
  rational characteristic-zero form of the Hodge lifting argument of Lan, *Arithmetic
  compactifications of PEL-type Shimura varieties*, 14 March 2021 revision, §§2.2.2
  and 2.2.4.
- `cmPolarizedActionArtinianLifting` proves the statement unconditionally from
  `abelianArtinianLifting` and the comparison
  `artinianPolarizationCohomology_of_poincareTensor` applied to `artinianPoincareTensor`.
- `normalizedPolarizedActionLiftsAlong_spec` gives the lifting property
  `NormalizedPolarizedActionLiftsAlong` along the test morphism `Spec φ`. A normalized
  action over `Spec R` satisfies the determinant and dimension condition by
  `determinantDimensionCondition_iff`. The lift from `cmPolarizedActionArtinianLifting`
  satisfies it again by `harrisTaylorCMArtinianNormalization`, so it is normalized.
- `disconnectedClassTowerPullback_specTestMap_surjective` is the conclusion of the module.
  For every Harris level `U`, restricting classes of the disconnected class tower
  (`disconnectedClassTowerPullback`) along the test morphism `specTestMap φ β` from
  `Spec B'` to `Spec B` is surjective. The private lemmas follow the reduction in
  `HarrisTaylorCMArtinianReduction`:
  - `admissibleArtinianSpec`: every local Artinian spectrum over `Spec F` is an admissible
    CM base, because it is connected and Noetherian and has relative dual schemes.
  - `unpointedClassTowerPullback_surjective_of_normalizedPolarizedActionLifts`: at a
    geometric point, the lifting property and surjectivity on fundamental groups
    (`specArtinianMonodromySurjectivity`) give surjectivity of the pointed class base change
    (`classBaseChange_surjective_of_normalizedPolarizedActionLifts`). Evaluation at the
    point (`unpointedClassTowerEvaluationIso`) carries this to the unpointed class tower.
    `classTowerPresentationEq_surjective` handles the change of presentation.
  - `disconnectedClassTowerPullback_surjective_of_connected`: for connected admissible
    bases, the component inclusions are isomorphisms of admissible bases, so the
    componentwise restriction agrees with the connected one up to isomorphisms.
