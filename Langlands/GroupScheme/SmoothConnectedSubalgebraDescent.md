# Descent of smooth connected commutative groups

`Langlands.CommGroupScheme.SmoothConnectedSubalgebraDescentStatement` asks
for a model of a smooth commutative group with geometrically connected
fibres over `Spec A`. The model lives over a finitely generated
`ℤ`-subalgebra `T` of `A`, is smooth and commutative with geometrically
connected fibres, and comes with a group scheme isomorphism after base
change along the inclusion of `T`. No properness or affineness of the group
is assumed.

This is an internal approximation statement for the study of Chevalley ranks.
It combines the ideas of the scheme and group law subalgebra descent
statements with the base change property of the smooth relative identity
component. After descending the smooth group, one can pass to its relative
identity component to obtain the desired connected fibres. Geometric
connectedness over `Spec A` ensures that this operation preserves the
original group there. This module states the result.
