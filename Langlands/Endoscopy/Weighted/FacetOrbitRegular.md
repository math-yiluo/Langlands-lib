# A regular toral test for translated filtrations

The arguments in `Orbit` reduce an integral containment test for an entire
torus to one for a single vector. `exists_regular` applies `regular_residue`
from `FacetMotionToralRigidity` to avoid all root hyperplanes and lifts this
functional at depth zero by `exists_toral_lift`. A nonzero reduction forces
valuation zero by the kernel criterion for graded reduction. The lifted
functional, its integrality and the data of its leading term are recorded
in `RegularLift`. The chart realization makes its toral vector fixed over
the tame field by `PositionDescent.smul_expand_of_fix`.

`RegularLift.torus` uses the regular centralizer computation of
`LeadingSubsystemProof`. The map `toLie` transports the pinned Lie algebra
by base change and the chart conjugation, intertwining the two adjoint
actions. In `RegularLift.detect` the regular reduction leaves no remaining
roots, so the deeper correction in `LeadingPair` can be zero. Applying
`leadingAbsolute_of_normalized` to the inverse translating element gives a
factor centralizing the lifted vector and a factor preserving every depth
bound. The first lies in the chart torus and fixes every toral vector. Thus
every integral toral vector passes the translated depth-zero test. When the
absolute root index is empty, the centralizer calculation at zero places the
whole geometric group in the chart torus, avoiding a nonzero leading-term
hypothesis in that case.
