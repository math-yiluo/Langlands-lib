# The transfer factor at the moved point of the twisted Levi

`Unramified.SurvivingClasses.sourceFactor` evaluates the group coefficient
at the actual moved source. It multiplies by the component index there and
divides by the common scale. These choices follow `LeviMatching` and
`ClassFactor` for the comparison in Waldspurger §5.4, (5) to (6).
`sourceFactor_eq` proves that for any diagram at that point the result is
the adjoint factor times the ratio of the two lifts. Both cancellations
use nonzero values, with the index condition supplied by `index_spec`.
`moved_sourceFactor` relates this expression to the factor in `ClassDescent` when the
character restricts correctly and conjugation transports neutral subgroups.

`CoveringLevi.MatchedExpansion.compare_source` uses the given matched
expansion and a character transport to the pinned Lie factor. First the
expansion's left translate is identified with the moved point by the
injectivity of the twisted Levi inclusion. Its pinning and the extension
values at the normalized origins give the coefficient in `OrbitExpansion`.
Applying `OrbitExpansion.refinement` uses the Levi character at the
transporter, with its inverse acting on the projected Lie point. Finally,
transport of the cohomology character compares the Lie factors after
cross multiplication by their base values. Cancelling the nonzero pinned
base gives precisely `MatchedExpansion.scalar`, independent of the class
and refining transporter. The theorem requires the equality of geometric
coordinates of the proposed Lie point with that refined point. It uses no
face, quotient measure or extension of the character to the ambient group.
