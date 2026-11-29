# The separated algebraic étale subsite

The inclusion of the separated algebraic étale tests into the small étale site is fully faithful. A morphism over the scheme base commutes with each structure map to the field. Mathlib's affine étale tests are cover dense and have separated sources, so their covering sieves show that the separated tests are also cover dense. With the restricted topology this gives a dense subsite.

For schemes in universe `u`, limits indexed by categories with objects in universe `u + 1` and morphisms in universe `u` supply the pointwise right Kan extension in Mathlib's dense subsite comparison. Under this hypothesis `separatedAlgebraicEtaleSheafEquivalence` gives the equivalence with the full small étale sheaf category.

Composing this equivalence with the adjunction on separated tests gives `fullAnalyticEtaleAdjunction`. Its left adjoint is the existing analytification of sheaves, with the small-index recognition, analytic left Kan extensions and weak sheafification used in that construction. Its right adjoint extends the direct image from the separated objects to the full small étale site. This gives a full small-site formulation of the inverse-image convention in Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §§4.1 and 7.1, pp. 82 and 127–128.
