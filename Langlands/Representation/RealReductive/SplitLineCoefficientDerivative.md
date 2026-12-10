# Matrix coefficient derivatives on affine split lines

`SplitLineCoefficientDerivativeStatement` identifies the derivative of
\(t\mapsto \langle x,\pi(g\exp(T+tY))y\rangle\) with the matrix coefficient
obtained by applying \(d\pi(Y)\) to the smooth compact-finite source vector
\(y\). This gives the coefficient differentiation used in the radial
calculation in Langlands, *On the classification of irreducible
representations of real algebraic groups*, §4, pp. 66–67.

The split exponential converts addition into multiplication.
`hasDerivAt_action_exp_smul` differentiates the orbit along the corresponding
one-parameter subgroup. Composition with the continuous linear action of
\(g\exp(T)\) and the inner product with \(x\) gives the formula at any real
parameter.
