# Distributional vector-field derivatives

On an open set in a finite-dimensional real normed vector space,
`vectorFieldDivergence` takes the trace of the derivative of a vector
field. `vectorFieldDivergenceTest` is the continuous real-linear
operator \(f\mapsto -Vf-f\,\operatorname{div} V\) on smooth compactly
supported real tests. Its dual action on distributions is the vector-field
derivative relative to a constant density. The output support lies in the
input support, and the operator respects subtraction of smooth vector fields.

If a distribution annihilates these test derivatives for a finite
family \(V_i\), it also annihilates the corresponding derivative for
\(\sum_i \beta_i V_i\) with smooth coefficients. The product derivative
of each \(\beta_i f\) yields precisely the derivatives of the
coefficients that appear in the divergence of the sum.

The density convention is the one used for differentiation of
distributions in Nolan R. Wallach, *Real Reductive Groups I*, §8.A.3.
