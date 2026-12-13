# Pulling back the lift identity under local field isomorphisms

`KPLiftRingEquivStatement` concerns a homeomorphic field isomorphism $e:F\to E$
between characteristic-zero nonarchimedean local fields and an isomorphism $\mu$
of the groups of $n$-th roots of unity identifying the two pairings and the two
faithful coefficient characters. A topological group isomorphism of the twisted
covers is assumed to induce $\mathrm{GL}_r(e)$ on the base groups and $\mu$ on the
coefficients. The twist parameter $c$ is the same. If the two representations over
$E$ satisfy `IsKPCharacterLift`, their pullbacks satisfy it over $F$.

The proof `kpLiftRingEquiv` derives this from the definition in `KPCharacterLift`.
The normalized absolute value is preserved by `LocalField.residueNormalizedAbsoluteValue_map`.
Together with `BaseChange.map_weylDiscriminant` this treats both the discriminant
factor and the character lift constant. Regular semisimplicity is preserved because
mapping coefficients preserves separability of the characteristic polynomial.

For the star map, the $n$-th power of a lift is independent of the section by
`pow_eq_kpNthPowerLift`. The pairing identifies the determinant corrections.
In even degree `kpStarSign_ringEquiv` identifies the signs, and the coefficient
isomorphism carries the unique nonidentity square root of one to its counterpart.
Thus `kpTwistedStarMap_ringEquiv` holds for all matrices in the group. On a common
power fibre the quotient of stars lies in the coefficient group, which gives
`kpTwistedStarLiftRatio_ringEquiv` there.

Finally, `JacquetLanglands.HasCharacterValue.comp_equiv` transports the character
values. The proof reindexes the sum along the bijection of general linear groups
and compares each term, using the quotient identity exactly on the power fibre.
