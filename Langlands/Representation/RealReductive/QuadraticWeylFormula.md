# Quadratic comparison from localized Weyl integration

`QuadraticWeylFormula` records the data needed to compare a group integral with a finite family of Cartan terms. It fixes additive Haar measures on the Lie algebra and Cartan algebras and smooth compact windows equal to one near zero. The Cartan weight is the window times the restriction of a common weight, divided by the Weyl group order. The two substantive conditions are the following.

* A smooth compact test gives integrable Cartan amplitudes and a smooth compact Lie algebra amplitude whose value at zero is the test value at one. Its quadratic integral is the sum of the Cartan quadratic integrals.
* For a Schwartz approximation with convergence in all mixed seminorms, differences on each Cartan are quadratic errors of order given by the Lie algebra rank whenever the amplitudes are integrable.

The definition isolates these hypotheses so their analytic consequences can be proved independently of the choice of exponential charts. Given compact approximants whose values at the identity also converge, choose the group amplitude for each approximant. Subtract the sum for the original function and distribute subtraction over the finite sum. Each resulting difference is an error of the required rank, giving `HasQuadraticComparison`.

Under the stationary phase and dilation estimates, the normalized sum after dilation differences tends to $c f(1)$ for a single nonzero constant $c$ independent of the test. For a function with vanishing split orbital integrals each positive split rank contribution vanishes pointwise, including at the singular points by the discriminant factor. If all the Cartans have positive split rank, the sum is zero. Taking the difference order equal to dimension minus rank and using uniqueness of the limit proves `zero_of_split`. If all but one have positive split rank, `reduce_to_single` reduces the sum and the remaining integrability condition to that one Cartan.
