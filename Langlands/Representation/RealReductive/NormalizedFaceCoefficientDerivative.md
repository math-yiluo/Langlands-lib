# Derivatives of normalized Hilbert face samples

`NormalizedFaceCoefficientDerivativeStatement` specializes affine split-line
differentiation to the normalized samples used to extract leading face
coefficients. The ray parameter, the left compact factor, and the half-sum
normalization are fixed during differentiation. The varying zero Levi element
agrees on an open set with the exponential of an affine split line. A fixed
right compact factor can be incorporated by acting on the source vector first.

The proof applies `splitLineCoefficientDerivative` with the fixed left
multiplier given by the compact factor and the ray exponential. It multiplies
by the constant normalizing factor and uses the identity of the samples on a
neighborhood of the point of differentiation. A second use of the derivative
formula gives continuity of the differentiated samples on the same open set.
These are the sample hypotheses for differentiation of the leading term in
Langlands, *On the classification of irreducible representations of real
algebraic groups*, §4, pp. 66–67.
