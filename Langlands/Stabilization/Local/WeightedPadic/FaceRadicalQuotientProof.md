# Projecting the composite radical and its measure

`faceRadicalQuotient` uses the homeomorphisms in `compositeRadical` for both
charts. On the target composite radical, take the inner component of the
inverse product coordinates. The multiplication formula
`CompositeRadical.left_mul` shows that this is a homomorphism. It is open and
continuous as a product projection in those coordinates. Each inner element
lifts by setting the outer component to one.

The preimage of the inner intersection is the composite intersection. For the
forward implication, use the source product coordinates with the given outer
component. For the converse, uniqueness of the Levi and unipotent components
under `StandardChart.embedding` identifies the inner component in the two
product descriptions. `leftQuotientHomeomorphOfOpenHom` now gives the required
homeomorphism of left quotients.

Every right translation on the inner quotient lifts to a right translation on
the composite quotient by surjectivity. Thus the pushed measure is right
invariant. The homeomorphism preserves regularity and nonvanishing, so
`exists_pos_smul_eq_of_rightInvariant_quotient` compares the pushed measure
with the inner quotient measure by a positive real constant.
