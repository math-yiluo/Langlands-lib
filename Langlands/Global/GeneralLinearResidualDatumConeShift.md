# Shifting a residue on the individual inversion cones

Fix source labels $L$, a pair $(j,h)$ and a permutation $w$.
`InInversionResidueRegion` requires the inequalities of `InInversionCone`
and the strict bound $x_a-x_l<1$ for each equal-label inversion $(a,l)$
other than $(j,h)$. These conditions refer to the particular permutation.

## Bounds on a segment

If two real bases satisfy the conditions, their segment remains in the
cone by linearity. For each remaining inverse factor take the smaller of
$1-(x_a-x_l)$ at the two endpoints. This is positive and bounds the
modulus of the corresponding denominator factor from below everywhere
over the segment, by considering its real part. Multiplying gives a
uniform positive lower bound, including the empty product case.
Real parts stay bounded by the sum of the endpoint norms.

`RegularOverBases` means that the given scalar function is holomorphic
on an open set containing all the indicated planes and satisfies a
polynomial bound there on those planes. `RegularOnInversionCone.residue`
applies the segment estimates to the quotient `inversionResidue`. It
uses the intersection of the numerator's analyticity locus with the
nonvanishing locus of the remaining denominator.

## The whole family

`coneResidues` gives the quotient for terms with $w(h)<w(j)$ and the
zero function for the other terms. On a dominant wall with complex gap
one, `dominantEntry_eq_coneResidues` identifies the grouped entry of
this family with the one obtained by completing all numerators to the
common clearing. This follows pointwise from
`IsDominantWall.residue_completeInversionNumerator` inside the finite
sum defining `blockSum`.

Assume `HasConeBounds` and that both real slot vectors belong to the
indicated regions for every term inverting the pair. Then
`HasConeBounds.residue_segment` gives `HasRegularPlaneSegment` for the
family. `HasRegularPlaneSegment.of_each` intersects the finitely many
open sets and applies `exists_common_polynomial_bound` to the individual
estimates. This is the input to the grouped plane shift of
`GeneralLinearResidualDatumOuterShift`.
