# The multiplicity space of a commuting Harris type

For a representation `α` of the scalar-at-distinguished subgroup and a
Harris module `V`, `HarrisMultiplicity` is the space of intertwiners from
`α` to the subgroup restriction of `V`. The distinguished compact
and Lie actions on the intertwiner space are postcomposition. They
are well defined because the scalar-at-distinguished subgroup commutes
with the distinguished pair.

For a finite irreducible type with nonzero multiplicity, evaluation of an
intertwiner at a source vector gives a linear bijection from the tensor
product of the multiplicity space and the type onto `V`. Injectivity comes
from `intertwinerTensorEvaluation_injective`. The image is stable under
the distinguished pair and the commuting subgroup. The subgroup product
and the scalar-at-distinguished tangent stability then give invariance
under the full Harris pair. The image is nonzero and the full module is
irreducible, so evaluation is surjective.

The same image construction applies to an invariant subspace of the
multiplicity space. If it is nonzero, its evaluation image is all of `V`.
Projecting the corresponding tensor to the quotient of the multiplicity
space shows that the invariant subspace is the whole space. These
arguments derive the irreducible distinguished multiplicity factor in the
real unitary product of Kottwitz (1992), p. 655.
