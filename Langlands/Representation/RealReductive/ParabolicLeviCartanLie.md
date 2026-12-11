# Complex Lie directions of a Levi Cartan centralizer

`ParabolicPair.complexLeviCartanDirections` is the complex span of the
split directions and the image of the chosen real Cartan of the
identity component of the zero Levi. `commute_of_mem_complexLeviCartanDirections`
proves that the elements of this span commute. For a compact Cartan,
`span_fixed_complexLeviCartanDirections` shows that the span is generated
by elements fixed by the conjugate extension of the positive
involution. The split directions are fixed, and multiplying each
compact Cartan direction by \(i\) gives a fixed element.

On full real points, `mem_complexLeviCartanDirections_iff` identifies
this span with the exponential Lie algebra of the Cartan centralizer
in the complex Levi. The split and Cartan directions belong to the
exponential Lie algebra of the complex Levi and commute with the
compact Cartan. In the converse direction, an exponential Lie vector
of the centralizer lifts to the complexified ambient Lie algebra.
Differentiating its commutation with the ambient Cartan gives a Lie
bracket equation. Taking real and imaginary parts puts both real
directions in the normalizer of the ambient Cartan, which equals that
Cartan by self-normalization.

Finally, `exists_expUnit_eq_of_mem_complexLeviCartanCentralizer`
proves that exponentiation from the span onto the centralizer is
surjective. Commutation makes the exponential image a subgroup.
The exponential chart puts a neighborhood of the identity inside
that image, so it is open and closed. Connectedness of the
centralizer gives surjectivity.
