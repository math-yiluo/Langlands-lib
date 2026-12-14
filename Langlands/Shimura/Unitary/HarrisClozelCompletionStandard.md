# Standard Hecke tests at a single completion

For a positive rank $r+1$, `rationalStandardHecke` represents the characteristic
function of the standard diagonal double coset with $i$ uniformizers by an element
of the rational level Hecke algebra. `completionStandard` uses that test at one
place $w$ of the CM field over $p$ and the index-zero test at all the others.

At a chart over a prime unramified in the CM field, fix a spherical base-change
homomorphism. On hyperspecial fixed vectors of a subquotient of the unitary
principal series of an unramified character $ξ$, `completionStandard_act` gives
the scalar of the transferred test. It is the standard Hecke scalar at
`unitaryBaseChangeEigenvalues c ξ w`, with the positive square-root normalization.

For an irreducible admissible unitary-group representation, the theorem
`isUnramifiedBaseChange_iff_common` characterizes `IsUnramifiedBaseChange` by
nonzero fixed spaces on both sides and `HasCommonStandardScalars`. The latter
requires a common scalar on the two entire fixed spaces for each $w$ and $i$.

## Origin and proof

This is a consequence of the local Satake and principal series descriptions.
The double-coset indicator is rational, compactly supported and bi-invariant,
so `IsRationalLevelTest.exists_hecke` applies. With the subgroup of volume one,
`integral_cosetFunction_mul` identifies its sum against the spherical section
with the integral giving the Satake character. The defining values of that
character give `rationalStandardHecke_sum`. In `completionProduct_act` all the
index-zero terms have scalar one, leaving the stated action at $w$.

The principal series witness in the base-change relation gives the common
scalars directly. Conversely `exists_unitaryPrincipalSeries` provides a
character from the nonzero unitary fixed space. Evaluating the common scalar
and the computed one on a nonzero vector identifies them, giving the required
spherical spectrum at each completion.
