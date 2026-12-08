# Multiplier-one orbit models of the real level slices

For a finite level \(J\), the real slices of the adelic quotient are
quotients of the full real norm-one group. Each such slice splits into
open orbits of the multiplier-one subgroup. The subgroup
`multiplierOneSliceSubgroup` stabilizes a point of such an orbit, and
`multiplierOneSliceMeasure` pulls back the real slice measure to that
orbit quotient.

The adjoints of the real slice embeddings detect the finite-level fixed
vectors. On each slice the multiplier-one orbit restrictions jointly
detect its \(L^2\) vectors. The composite of an adjoint slice embedding
and an orbit restriction is a bounded intertwiner for the multiplier-one
action, denoted `multiplierOneSliceRestriction`.
`exists_multiplierOneSliceIntertwiner` chooses one such composite that is
nonzero on the given vector.

On a level-fixed vector, extending the adjoint back by the slice embedding
gives multiplication by the slice indicator almost everywhere. The
level-averaging lemma first constructs a vector with this extension.
Pairing its extension against every embedded slice vector identifies it
with the adjoint.
