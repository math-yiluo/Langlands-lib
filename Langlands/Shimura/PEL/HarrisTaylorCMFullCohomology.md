# Cohomology of the Harris CM form complex

`cmHarrisFullCochainCohomologyEquiv` identifies relative Lie algebra
cohomology at a small Harris CM level with the cohomology of the global
translated-cover forms. It is induced by `cmHarrisFullCochainSection`.

The diagonal group and Lie actions on the coefficient tensor satisfy
adjoint covariance. This follows from covariance on the fixed-level
smooth functions and on the algebraic coefficients. Covariance and the
relative differential identity ensure that the alternating
Chevalley–Eilenberg differential preserves the relative cochains.

The form comparison is bijective in each degree and commutes with the
differentials. Every form cohomology class has a cycle representative.
The cochain corresponding to that representative is a cocycle by
injectivity in the next degree. This proves surjectivity on cohomology.
In positive degree, a cocycle with zero form class maps to a form
boundary. Its primitive has a relative cochain preimage in the previous
degree, whose differential equals the original cocycle by injectivity.
In degree zero the vanishing form class gives a zero form, hence a zero
relative cocycle.
