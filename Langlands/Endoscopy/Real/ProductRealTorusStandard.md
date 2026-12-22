# Stable real torus coordinates from the standard representation

`IsOrthogonalImage` means that a linear isomorphism identifies the orthogonal
action on `Space m ℂ` with a given matrix action on columns. In particular the
dimension is $2(m+1)$. For an admissible orthogonal section the numbered basis
`orthogonalBasis` gives such an isomorphism for its standard image `toGL`.
Two realizations of the same dimension differ by a general linear conjugation,
obtained by composing the two coordinate maps. Conversely, a change of matrix
representative transports the isomorphism. This formulation allows the matrix
dimension to be written as `s.NO` without casting a representation.

Choose an enumeration $E$ of the planes by `Half m`. Append a zero to the
weights $k$ and transport them by $E$. `stable_image_iff` identifies two
conditions on the orthogonal action.

* It has the corrected standard lift of `ofWeights` for that list as a matrix
  realization.
* It satisfies `HasRealTorus` for $k$, with the change of basis in the special
  orthogonal group.

In one direction compose the matrix realization with `evenBasis` and use
`evenBasis_action`. The resulting weight basis can be chosen orthogonal and
oriented by `IsWeightBasis.specialize` in `RealTorusStatement`. In the other
direction compose the oriented weight basis with the inverse of `evenBasis`.
This gives `stable_class_iff` for any matrix realization. For a discrete sum
with the specified angular factors, `stable_spectrum_iff` then follows from
`lift_class_iff` and injectivity of the ordinary torus character as a function
of the shifted weights.

`IsOrthogonalImage.conjugate` also applies without a shape or a choice of
angular factors. If one action admits this normal form and two standard images
have the same general linear class, transport the weight basis to the second
action. The reflection on the plane of weight zero permits the orientation
correction in `IsWeightBasis.specialize`. Thus `HasRealTorus.conjugate` gives
a special orthogonal conjugation. The zero plane is part of the hypothesis.
