# Translation on the identity coset

Suppose a module $X$ for $G$ has a coset projection whose image is identified
with a module $Y$ for $G^\circ$ by `GKModule.CosetFiber`. For a module $F$
for $G$, `CosetFiber.translation` identifies the fiber of the translated
module with the translation of $Y$ by `F.restrictComponent`. The character
on the full group is the pullback of the one on $G^\circ$ under the canonical
equivalence of enveloping centers. Both groups are assumed to be of inner type
for the block constructions.

This is a consequence of the definition of translation as a tensor product
followed by a joint generalized eigenspace. First `restrictComponent` uses the
inclusion of the compact subgroup of $G^\circ$ into $K$ and the inverse of the
canonical complex Lie equivalence. The compact orbit span can only decrease.
The inclusion carries tangent curves to tangent curves with the corresponding
tangent vectors, and conjugation in the ambient algebra gives the same adjoint
action on both sides.

`CosetFiber.tensor` tensors inclusion and projection with the identity of $F$.
The compact and Lie formulas follow on pure tensors, and
`IsCosetProjection.rTensor` supplies the coset identities. For the block step,
`lift_comp_apply` and surjectivity of the equivalence of centers identify the
joint generalized eigenspaces before and after transport of the Lie action.
Both maps then preserve the corresponding blocks by
`mapsTo_generalizedEigenspace_of_center_intertwines`. Their composite is the
projection of `IsCosetProjection.block`.
