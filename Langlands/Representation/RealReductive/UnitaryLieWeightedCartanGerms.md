# Vandermonde-weighted restriction of ambient smooth germs

`unitaryWeightedCartanGerm` pulls an ambient smooth germ at a diagonal
parameter back along the angle map and multiplies by the angular
Vandermonde. Its value at the base angle is the ambient germ value
times that Vandermonde.

At regular angles the weighted pullback intertwines the coordinate germ
Laplacian and the negative-trace germ Laplacian on conjugation-invariant
representatives smooth on an open neighborhood. The coordinate germ
Laplacian is the sum of the second derivatives in the coordinate
directions. The identity follows by applying
`unitaryAngleLaplacian_weightedInvariant` on the open neighborhood
where the angles stay regular and the representative stays smooth.

The pullback also intertwines every characteristic multiplication
operator. The ambient characteristic coefficient on the diagonal is
the evaluation of `unitaryCartanCoeffSymbol` at the angles. The two
germ products therefore agree pointwise by commutativity of complex
multiplication.
