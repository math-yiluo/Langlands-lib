# Lower orbit coefficients on the fixed compact pictures

`lowerCoefficientCompactPicture` proves `LowerCoefficientCompactPictureStatement`
from `RationalWeakExpansionRegularPointInputs`. It evaluates the lower orbit
coefficient of a smooth section at the transported twist and a point of the
lower Levi. The compact picture uses the compact subgroup of the given lower
density package, and the coefficient uses its original compact probability
normalization.

For a dynamic parabolic, `unitaryOrbitCoefficientMap_parameter` identifies
the orbit coefficient at a circle parameter with the coefficient of the
section value at its literal inducing representative. The definition of
`dynamicSectionCompactPicture` restricts that value through
`productInducedCompactEquiv`. Applying the inverse equivalence recovers the
value, so the coefficient on the compact picture agrees with the orbit
coefficient. Using `leviUnitaryCoordinates` and its inverse gives the same
comparison expressed at a unitary character.

To apply the comparison to a lower section, `lowerOrbitMap_orbitMap` sends
the upper twist to the twist by the conjugated unitary character.
`lowerCharacterConjugation_apply` and `lowerUnramifiedCharacterConjugation_apply`
identify the two conjugated characters used by the orbit coefficient and the
compact equivalence. The composite coefficient map is definitionally
`lowerCompactCoefficient` by the definition of `lowerRepresentation`.
Evaluating the map equality on the section's compact picture and then at the
specified lower-Levi point gives the statement.

The comparison implements the compact realization of the lower coefficients
used by Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, Proposition V.1.1, printed pp. 288–289, and the
weighted form in the proof of VI.3.1, printed p. 304
(`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`).
