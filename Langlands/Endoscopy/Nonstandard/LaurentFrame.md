# Computing the generic characteristic in the Laurent frame

`LaurentFrame.characteristic` computes the characteristic of the generic
Lie section of an integral model with a `PinnedFrame`. It takes an
adjoint conjugacy to a toral tangent and a formula for the value of each
character differential on that tangent. The result identifies the
geometric restriction of the characteristic with the image under the
twisted Weyl cover of `toralPointMorphism X` in the specified frame.

The proof uses the coefficient algebra of `PairedFrameProof` on the
separable closure of the Laurent field. `inverse_square` replaces the
composite base map by its equal coefficient map and rewrites the torus
inclusion in the direction of the inverse geometric isomorphism.
`frame_square` applies this calculation to the inclusion and weights of
the pinned frame. Applying `LaurentSplit.exists_vector` gives a vector in the split group above the
original tangent with the required split characteristic.

`LaurentTangent.genericPoint_frame` identifies its image with the
geometric restriction of the original section. The differential cancels
against its inverse in the definition of the characteristic on the
integral Lie scheme. The formula `KostantPair.characteristic_frame` and
the chart equation for the twisted cover reduce the result to the split
calculation. The pullback adjunction identifies the two presentations of
the toral point by projecting to the split space in `point`.
