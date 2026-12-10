# The real degree in automorphic isolation

An irreducible real constituent in the automorphic decomposition is unitary
on the slice where the absolute value of the similitude multiplier is one.
Its central character is continuous. In logarithmic coordinates on the
positive scalars it has the form \(t\mapsto \exp(ct)\) for \(c\in\mathbb C\).

`RealRepresentation.isHarrisEssentiallyUnitarizable_compactAction` uses the
Hilbert inner product on the finite vectors. The central scale of a real
point is the square root of the absolute value of its multiplier. The inner
product therefore transforms by \(|\nu(g)|^{\operatorname{Re} c}\).
Along a real exponential curve the scale is
\(\exp(t\,d\nu(X)/2)\). Differentiating the inner product gives the
infinitesimal condition with the same exponent in the Harris chart.

The discrete decomposition of the forms of the inverse coefficient character
gives a locally finite sum of real constituents, with copies indexed by bases
of their finite adelic factors. The relative cohomology commutes with this
sum. The coefficient character cohomology equivalence identifies each
constituent's cohomology with its cohomology with full coefficients. The
finite vectors are irreducible, admissible, and essentially unitarizable, so
degree concentration on the actual archimedean pair makes every summand zero
outside the middle degree. The fixed-level cohomology injects into this global
cohomology by the compact open averaging retraction.
