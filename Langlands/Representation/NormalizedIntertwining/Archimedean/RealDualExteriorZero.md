# Exterior translation on one real block in either order

`RealDualExteriorOccurrence` concerns two real inducing blocks. Assume that the tensor on block $i$ with the shifted dual exterior power of degree $p$ has central projection the desired block at a specified infinitesimal character. Keep the outer exponent there fixed. On block $j$ keep the block itself fixed and add the trace shift $c$ to its outer exponent. Then the desired induction occurs as a subquotient of the starting induction tensored with the ambient shifted dual exterior power of degree $p$. Either block can occur first.

`realDualExteriorZero` identifies the degree-zero coefficient space with a line using the basis indexed by the empty set. The compact action is trivial by the formula for the exterior power of a linear map on alternating generators. Its Lie action is $c\operatorname{tr}$ since the sum defining the derivation has no terms in degree zero. Tensoring with a generator of this line is therefore a bijective embedding with offset $c$ in the sense of `OffsetBlockEmbedding`.

In `realDualExteriorOccurrence` the other embedding comes from `realBlockTensorEmbedding_of_projection` with offset zero. Apply `realDualExteriorOffset` in bidegree $(p,0)$ or $(0,p)$ according to the order of the blocks.
