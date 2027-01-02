# The two projections as z-extensions

`AuxiliaryDualFibre.projectionExtension` applies to the pullback square of
`AuxiliaryFibreProduct.isPullback` and to its transpose. Given three
z-extensions of a common group with such a square on their source groups,
it presents the first projection as a z-extension. Its source and projection
are unchanged, so the same dual model may be used for each presentation.

The proof uses the pullback and the defining properties of the extensions as
in `ZExtensionPullback`. The kernel inclusion lifts the trivial homomorphism
and the second kernel inclusion. The latter is closed, so closedness follows
from separatedness of the second projection. Centrality follows by checking
both projections. The first projection is fppf by base change. On every test
scheme, a point of its kernel projects under the second projection to a point
of the second kernel. Lifting that point through the given kernel torus
recovers the original point by uniqueness in the pullback. This proves the
full kernel equality. Reductivity and simple connectedness of the derived
group are inherited from the supplied z-extensions.
