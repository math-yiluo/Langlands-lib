# A nonzero leading coefficient on a separating face ray

`exists_faceRayLeadingCoefficient` chooses an interior ray for a coefficient
expansion with finitely many leading exponents and nonpositive real parts on
the open chamber. If the set of neutral exponents is nonempty, the ray
separates their frequencies and preserves a nonzero coefficient at the
largest ray degree among their coefficient polynomials, uniformly over the
other arguments of the expansion.

The neutral set is finite and is the same at every interior direction. The
proof maximizes the total degree among the nonzero neutral coefficient
polynomials using the uniform degree bound of the expansion. A monomial
attaining that degree gives a nonzero top homogeneous component.
`exists_genericFaceRayDirection` then gives an interior direction preserving
this component and separating the neutral frequencies. Restriction to a
line through the origin does not increase total degree.

This gives the nonzero highest-degree term in the face expansion used in
Langlands, *On the classification of irreducible representations of real
algebraic groups*, Lemma 4.10.
[Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
