# Derivative limits for normalized face samples on a complementary split line

`FaceRayLineSamplingDerivativeStatement` supplies common sample shifts and
weights for a finite set of neutral exponents. The same weights recover the
specified coefficient of any expansion with those neutral exponents, subject
to the pointwise degree bound. On a complementary split line,
the normalized samples converge to the selected ray coefficient, and their
derivatives converge to the derivative of that coefficient. The hypotheses
give two expansions related by differentiation along the line and a degree
bound for the neutral polynomials of the first expansion.

The split derivative identity gives the same degree bound for the second
expansion and identifies its extracted coefficient with the derivative of the
first. Differentiating a sample is a finite sum of normalized evaluations of
the second function. The same coefficient extraction then gives convergence
of these derivatives.

This implements the split-direction differentiation of the leading term in
Langlands, *On the classification of irreducible representations of real
algebraic groups*, §4, UBC typeset pp. 66–67.
