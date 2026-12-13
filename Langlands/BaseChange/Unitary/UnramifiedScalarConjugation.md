# Conjugation of the scalar test

This module gives the transport used in reducing the criterion in Keys
(1982), §3, printed p. 399, to simple reflections. The input is the
composition law of normalized intertwiners as in §2, printed p. 398.

The Weyl translate of an unramified character is trivial on the torus level
because that level is the kernel of the equivariant valuation. For matching
coroots, the inverse Weyl translate of one uniformizer element has the same
valuation as the other uniformizer element. Their quotient lies in that
kernel. Thus the two parameters coincide. Equality of the root kinds gives
equivalence of the tests.

For each of two conjugate stabilizer elements, `eq_groupoid` identifies a
normalized endomorphism with the groupoid operator by uniqueness of the
limit at every point of the level. Iwasawa decomposition makes these values
determine the whole vector. The groupoid law gives inverse maps for a Weyl
element and its inverse, and intertwines the two endomorphisms. Injectivity
and surjectivity then transport scalarity in both directions.
