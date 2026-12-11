# The compact Cartan denominator in exponential coordinates

For a base point `b` on a compact Cartan, `compactCartanDenominatorExp` is the product over positive roots `α` of the factors `exp(α(X)/2) − ξ_α(b)⁻¹ exp(−α(X)/2)`. Factoring out the first exponential in each term gives the exponential of the positive half sum times the usual denominator product at `b exp(X)`.

The finite product is smooth, and regularity makes it nonzero. The proof differentiates each factor as a difference of exponentials. At a regular point its derivative is the factor times the linear map `((t+1)/(t−1)) α/2`, with `t = ξ_α(b exp(X))`. The product rule then gives the Fréchet differential as the denominator times the sum of these linear maps. The formula uses the same root coefficients as the radial trace Casimir.
