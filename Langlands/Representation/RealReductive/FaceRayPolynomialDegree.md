# Detecting total degree on separated face rays

`faceRayPolynomialDegree` detects the total degree bound and the
vanishing of each homogeneous component of a coefficient polynomial
from its restrictions to interior rays that separate a given finite
set of exponents. The ray coefficient of degree \(d\) is the
homogeneous component of degree \(d\) evaluated at the ray direction.
If the component is nonzero, `exists_genericFaceRayDirection` provides
a separating interior ray on which it is nonzero. Applying this
criterion to the degrees of monomials in the support detects the
total-degree bound.

`hasNeutralPolynomialBound_iff_separatedRays` applies both criteria at
once to the neutral polynomials on a chosen set of coefficient
arguments. For exponents nonpositive on the open chamber, the set of
neutral exponents is constant across the interior rays. The resulting
equivalence detects the top-degree frequency support and the total
degree bound on the same rays.

The polynomial part of the expansion is the one in Langlands, *On the
classification of irreducible representations of real algebraic groups*
(1973), §4, equations (4.3)–(4.5) in the UBC typesetting.
