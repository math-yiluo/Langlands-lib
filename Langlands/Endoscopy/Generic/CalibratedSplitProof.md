# Assembly of the normalized comparison on an ordered split

The module proves `calibratedSplit : CalibratedSplitStatement`. The proof
destructures the single constructor of `SplitCalibration` and combines
three published results: `productMultiplicity`, `calibratedGerms` and
`coupledRows`.

## Multiplicity bounds for the germ models

`calibratedGerms` asks for `GermModel.Lattices` at the distinguished source
orbit and at every regular orbit of the product model. Each consists of the
`WhittakerLattices` condition, which `SplitCalibration` supplies, together
with proportionality of the Whittaker forms of every member of the family.

* At the source orbit the proportionality is the first half of the source
  hypothesis `UnitMultiplicity w'.U w'.χ X.Q.π`.
* At a regular product orbit $r$ with Whittaker data `plus r` and
  `minus r` on the two factors, `productMultiplicity` applied to the factor
  hypotheses at these data gives `UnitMultiplicity` for the external tensor
  family of `D.pos.Q.π` and `D.neg.Q.π`, for the product subgroup and
  `prodCharacter`. Its first half is the required proportionality; the
  family is the one whose characters define the product germ model.

## Comparison before and after averaging

`calibratedGerms` is applied to the unaveraged matching relation of the
lifted tests, with the remaining data of `SplitCalibration` (classical
forms, torus actions, the epsilon identity, the weights and slices, coset
volumes and integrals, ranks, orbital neighbourhoods and square shifts).
Of its conclusion the proof uses that all regular measures of both models
are invariant orbital measures, and a `GermComparison` whose two models are
the given ones and whose Lie relation is `LieMatches Y Z` for the given
rows.

`coupledRows` then takes this comparison, the identifications of its
models and Lie relation, the invariance of the regular measures, the three
`OuterLift`s and the two `CoupledRows` hypotheses, and returns `SplitGerms`
for matching after the source average and the two factor averages, which
is the conclusion of `CalibratedSplitStatement`.
