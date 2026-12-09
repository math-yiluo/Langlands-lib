# Product slope chamber comparison for finite-length Levi representations

Let \(F\) be a \(p\)-adic field and \(M\) a standard block Levi of
\(\mathrm{GL}_{n+1}(F)\). Fix a refinement of each block and write \(H\)
for the product of the resulting inner Levis. The outer Haar measure
gives the integral Levi volume one. The inner measure is the product
of the volume-one Haar measures on the inner Levis.
Let \(\kappa\) be a continuous circle-valued character of \(F^\times\).

`compactJacquetLeviChamber` applies to an admissible finite-length smooth
representation of \(M\) with a determinant-covariant endomorphism. It
compares the integral of a test function against the twisted character
density on the product of the regular slope saturations with the integral
of its \(\kappa\)-weighted normalized refined constant term against the
refined Jacquet character density on the product of the regular inner
chambers. Both functions may be any densities of the indicated twisted
distributions. The endomorphism on the inner side is the descent of the
outer endomorphism.

The proof uses the subspace of distribution pairs with locally integrable
densities satisfying the chamber identity for every test. Refined constant
terms are Schwartz–Bruhat functions by linearity, the tensor constant-term
formula, and the span of the tensor tests. This gives integrability on both
regions and allows addition and scaling of the density pairs. The zero
endomorphism has zero trace pair. In the irreducible case with nonzero
endomorphism, `kappaLeviIntertwinerTensor` factors it as a scalar times a
tensor of nonzero block intertwiners. The equivalence descends to the
refined Jacquet quotient and carries the descended endomorphism to the
same scalar times the descended tensor endomorphism, as checked on quotient
classes. The factor Jacquet representations are admissible and finite
length, so their locally constant regular character densities give the
comparison by `compactJacquetExternalChamber`.

`kappaRefinedJacquetPairedSpan` extends membership in the subspace from the
irreducible subquotients to the original representation. Uniqueness of
locally integrable densities almost everywhere, tested on Schwartz–Bruhat
functions, gives the equality with the specified pair of character densities.
The single-block chamber comparison formalizes the local compact Jacquet
trace argument of Clozel (1990), Proposition 2.1 and its corollary.
