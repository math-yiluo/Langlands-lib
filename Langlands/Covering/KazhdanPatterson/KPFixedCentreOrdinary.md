# Ordinary representations at an auxiliary place in a fixed sector

The pseudo-coefficient argument of Flicker and Kazhdan, *Metaplectic
correspondence* (1986), §28, p. 105, uses discrete series at the auxiliary
places. `IsKPOrdinaryEllipticFamily` records the properties needed on the
ordinary side for the [ordinary pseudo-coefficients](KPFixedCentrePseudoTests.md).
All ordinary representations are irreducible and square-integrable with a
common central character. Equivalence of any two ordinary representations
implies equivalence of the corresponding covered representations.

`isKPOrdinaryEllipticFamily_of_lifts` assumes good regular support,
`KPGoodRegularSupportStatement`, for the local covers. Take a family of
character lifts in the same unitary character of the whole centre of a
Kazhdan–Patterson cover, with the ordinary representations essentially
square-integrable. The covered representations need no additional
square-integrability hypothesis.

* Choose scalar characters of the ordinary representations. The
  [scalar power identity](KPFixedCentreScalarPower.md), using good regular
  support and the [local character theorem](KPCharacterLocalIntegrabilityProof.md),
  identifies each value at a scalar with the prescribed covered character
  on its scalar power lift. Thus these characters coincide and are unitary.
  The [unitary scalar criterion](KPLiftCentralCharacters.md) removes the
  real twists. In positive rank the scalar matrices identify the multiplicative
  group of the field with the whole ordinary centre. For an empty family
  the trivial character suffices.
* Transport the first lift to the second ordinary model by the given
  equivalence. Good regular support and the local character theorem give
  [determination by star values](KPStarCharacterDeterminationReductionProof.md).
  The [star character transform](KPStarCharacterTransform.md) then gives
  uniqueness of the lift with the prescribed centre. Forgetting the smooth
  representation structure gives the stated equivalence.

The proof uses the fixed covered character in both steps. It gives no
comparison between different covered central characters.
