# The integral formula for a level operator

The coefficient formula of `FacetHeckeRealization` uses an arbitrary Haar measure. This module derives the normalization from the coset sum defining the level action.

The left cosets $kgK$ making up $KgK$ are indexed by `HeckeCosets K K g`. The proof identifies membership in each coset with equality of points of the quotient by $K$. Injectivity of the coset point map gives disjointness. Each piece is measurable and has measure equal to that of $K$ by left invariance. A right $K$-invariant real function is constant on each piece and integrable there by compactness. Finite additivity of the integral proves `normalized_integral` after dividing by the positive finite volume of $K$.

Applying this to one coefficient of a translated group algebra valued function gives `doubleCoset_coeff`. Only real valued integrals occur.
