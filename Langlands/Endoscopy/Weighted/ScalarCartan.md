# Cartan vectors under scalar extension

Consider a pinning \(P\) of a group over \(F\) split over \(E\) and its
extension along the two towers \(F\to E\to L\) and \(F\to K\to L\)
as in `ScalarCellMap`. Let \(A\) be Levi coordinates for \(P\) and
let \(A'\) be `ScalarPinning.coordinates` for the extended pinning.

`ScalarPinning.cellMap_cartan` compares two regular Cartan representatives
\(z,z'\) in these coordinates. Suppose the parameters \(X,X'\) satisfy
\(X'(\chi)=\iota(X(\chi))\) for every character \(\chi\) of the based
datum, where \(\iota:E\to L\) is the given scalar map. If \(z\) has
coordinates \(A(X)\) and \(z'\) has coordinates \(A'(X')\), then the
Lie map of `ScalarPinning.cellMap` takes \(z\)'s ambient Lie vector to
that of \(z'\). This supplies the Cartan vector condition used to
compare rational pinned representatives.

`ScalarPinning.transportTangent` is the homomorphism of tangent kernels
obtained by field extension followed by the differential of the given
torus isomorphism. For a torus tangent \(\xi\), evaluate a character on its dual number
point and take the coefficient of \(\varepsilon\). This coefficient
for the extended tangent and extended character is the image under
\(\iota\) of the original one. Indeed, the pullback identification
preserves character values, and the toral tangent bijection is natural
for the coefficient map. Further transport of the tangent by an
isomorphism preserves the coefficient when the character is composed
with the inverse isomorphism.

The character equation `ScalarPinning.weight` combines exactly these two
operations. The two upper torus tangents therefore agree on all the
characters \(A'(\chi)\), which exhaust the full character lattice.
Injectivity of tangent coordinates on a split torus gives equality
of the tangents. Finally the differential of the torus inclusion
commutes with tangent extension. Applying the commuting square of
group and torus identifications gives the asserted equality in the
ambient Lie algebra.
