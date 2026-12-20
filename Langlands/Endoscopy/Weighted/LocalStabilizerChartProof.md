# The rational stabilizer of each induced representative

`localStabilizerChart` proves `LocalStabilizerChartStatement`.
For the chosen class write $t$ for its geometric transporter, $y$ for the
rational endpoint, and $g$ for the element diagonalizing the base point in
`LocalLieFamily.represents`. By `extend_endpoint`, the element $gt^{-1}$
diagonalizes $y$ to exactly the same pinned vector. Apply `full_of_pinning`
to that vector and `toralConjugation` to the new conjugator. This gives an
affine maximal torus representing the endpoint centralizer over the ground
field, together with its conjugation to the pinned torus over the separable
closure. Pulling the pinned characters back along this conjugation gives
the required chart by `conjugateToralChart`, using the original tangent
evaluations and the action and reflection identities of the Levi coordinates.

The general lemma `LocalOrbit.ambient_stabilizer` takes a closed Levi
inclusion, a closed subgroup representing the Levi centralizer and an
isomorphic model of that subgroup. To apply it here, factor the Levi inclusion through the first
parabolic in `LocalParabolics`. Both arrows are closed immersions. In
this lemma, `RationalLie.stabilizerStatement` first identifies
the centralizer points with the stabilizer in the Levi. Equivariance sends
this stabilizer into the ambient stabilizer. Conversely `LocalOrbit.inside`
lifts each element to the Levi, where `Lie.targetMapLinear_injective` shows
that it fixes $y$. The map from the proposed torus model is therefore onto,
using the inverse of the given field isomorphism. The composite from this
model to the ambient group is a closed immersion, so its rational point map
is injective and induces the topology. This gives the claimed topological
group isomorphism with the specified values.
