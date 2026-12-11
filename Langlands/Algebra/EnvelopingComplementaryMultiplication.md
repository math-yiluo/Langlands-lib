# Multiplication for complementary enveloping subalgebras

If \(Q\) and \(B\) are complementary Lie subalgebras of a
finite-dimensional complex Lie algebra \(L\), multiplication of their
images in the indicated order gives a complex linear equivalence
\[
U(Q)\otimes_{\mathbb C}U(B)\simeq U(L),
\qquad a\otimes b\longmapsto ab.
\]
The two subalgebras may have nonzero mutual bracket.

The equivalence is derived from the ordered Poincaré–Birkhoff–Witt
bases. Concatenating a basis of \(Q\) with a basis of \(B\) puts the
factors of each ambient monomial in two consecutive blocks.
`EnvelopingRightDerivative.pbwBasis_append` identifies the ambient
monomial with the product of those two block monomials. Thus
multiplication sends the tensor product of the two ordered monomial
bases bijectively to the ordered basis of \(U(L)\).
