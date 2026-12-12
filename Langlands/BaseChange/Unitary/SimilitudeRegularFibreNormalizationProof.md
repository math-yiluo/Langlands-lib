# Quotient measures on regular similitude norm fibres

`similitudeRegularFibreNormalization` proves the existence and scaling laws for
compatible measures on regular norm fibres. It uses
`SimilitudeModel.normalizedHaar_isMulRightInvariant` for the two volume-one
ambient Haar measures. These are the measures used for the local stable orbital
sums in Clozel's similitude comparison (Duke Math. J. 61 (1990),
(6.20)–(6.22), p. 291).

The reference regular centralizer is abelian, so its left Haar measure is right
invariant. Transport along the ordinary and twisted centralizer isomorphisms
gives two-sided Haar measures on the closed centralizers in both fibres. The
quotient measure existence theorem supplies measures compatible with these
transported measures and the respective ambient Haar measures.

On each rational class, composing a frame with a rational conjugation gives
another frame. The quotient of two such frames centralizes the reference
matrix, so it commutes with the image of its regular centralizer. For the upper
fibre, the ordered norm of a twisted conjugate is an ordinary conjugate of the
ordered norm, and the same argument applies to the scalar-extended reference
matrix.

Left translation carries the compatible quotient measure along rational
conjugation and preserves the orbital integrand under pullback. When the
reference Haar measure is multiplied by \(q>0\), compatibility makes the new
quotient measure \(q^{-1}\) times this transported measure. This preserves
integrability and multiplies the integral by \(q^{-1}\). The cover and
distinctness conditions on the two representative families provide a
bijection of their indices, yielding the identities for the two sums.
