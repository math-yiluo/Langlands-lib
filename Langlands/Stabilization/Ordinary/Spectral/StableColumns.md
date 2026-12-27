# Support from stable discrete slices

Arthur, *A stable trace formula I*, §7, pp. 97–100, describes the
stable domains and the support assertions in Global Theorems 2 and
2′. The outside sum for the discrete coefficient is (8.15), §8,
p. 113. The proper inducing terms enter (10.22), §10, pp. 145–146.
This module gives a conditional support deduction using the adelic
character coordinates and the weighted column calculation.

## Stable indices and outside sums

For a quasisplit site and a radius, `StableCoordinates` is the disjoint
union over infinitesimal parameters of the extended stable indices.
`stableEntry` is the coefficient obtained by evaluating the recursive
residual slice on the individual character test. `stableSupport`
selects the distinguished stable indices in each summand.

Assume the level covers and character compatibility of
`CoefficientElimination` and a nonnegative radius. `Covers.support`
applies the discrete support result in each slice. `cancelled_quasi`
identifies the assembled columns with the ordinary ones at a
quasisplit site using the comparison for lower groups and the
quasisplit formula for the endoscopic slice.

For a distinguished datum in a `Placement`, `StablePairs` assumes
quasisplit target and inducing sites. It specifies outside labels and
their maps to the adelic stable coordinates. The target discrete term
is a convergent sum of the resulting entries. Each proper branch weight
is a convergent sum of entries at its inducing site multiplied by the
specified factors at that twist.

## Propagating support

`domain` contains precisely the labels covered by one of two cases.
They either have a target outside label mapping to a distinguished
stable coordinate, or are induced from a discrete label admitting
such an outside label at its inducing site. In the second case all
relative twists are allowed.

If neither condition holds, every contribution to the corresponding
outside sum vanishes by discrete support. Uniqueness of the sum proves
`discrete_support` and `induced_support`. The final `support` theorem
uses quasisplit cancellation at all the sites and supplies these two
conclusions to `ColumnAssembly`. It still assumes the placement and
outside identifications, transfer compatibility and estimates, a
nonzero distinguished weight and inverse, the lower stable formulas
and the quasisplit full coefficient comparison. Equality of `domain`
with a given ordinary stable domain requires identifying the specified
maps with the actual outside restriction and induction maps.
