# Using the actual cocycle in the reverse construction

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue I*,
I.1.5 and I.3.4, use a cohomology class in the triplet. The product
formula in `ProductAt` fixes a representative. `ReverseReferenceStatement`
joins these conventions for a datum supplied at any representative of the
triplet class.

The cocycle occurring in the datum's conjugation equation is the image
of a unique Weil cocycle $b$ in that class. At reference $b$ there is a
unique datum with the same extension, parameter and actual cocycle. Its
automorphism subgroup and ellipticity are unchanged. There is a unique
bijection of embedded Levi indices preserving their extensions, and it
preserves both reverse commutants. Thus the test for placement of the
original index in any joint Levi is equivalent to the elliptic product
criterion of `ReverseCoordinates` at $b$. In particular, the change of
reference retains distinct embeddings as required in I.4.11.

This is a consequence of the matrix description of central cocycles
and the fact that the conditions defining embedded Levis only use the
ambient extension.
