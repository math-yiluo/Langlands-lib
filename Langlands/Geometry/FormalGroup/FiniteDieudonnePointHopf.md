# Hopf algebra of covector-valued points

The representing algebra `PointRing` carries a commutative, cocommutative
Hopf algebra structure. Its counit classifies the zero point, its antipode
classifies the negative of the universal point, and `pointComul` classifies
the sum of the two universal points over the tensor square.

This construction derives from `pointEquiv` and the abelian group law on
covector-valued points. As in the coordinate construction of
`GroupScheme.AffineLinearEmbedding.Coordinate`, composing the coproduct
with a test map out of the tensor square gives the sum of the two points
classified by its restrictions. Applying this identity twice reduces
coassociativity to associativity. The same identity reduces the counit
laws to the two unit laws, the antipode laws to cancellation with the
negative, and cocommutativity to commutativity of addition.

By the definition of the coproduct, the universal covectors are primitive.
The convolution power of an algebra map corresponds to the multiple of the
associated point. Since each point is linear on the original module, every
$p$-power killing that module kills the convolution points as well.
