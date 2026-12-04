# Integrating the compact coefficient kernel in the two zeta charts

The compact coefficient kernel is paired with an induced section evaluated at the product of its first compact parameter and the ambient unit. For the dual integral the evaluation uses the inverse ambient unit. In Iwasawa coordinates the parabolic covariance turns this evaluation into the action of the two diagonal units on the section at the second compact parameter, with the half-modulus as a scalar.

The triangular integrand uses the two compact translates of the test with the upper corner added to the diagonal coordinates. This is the compact kernel and translated test calculation in Godement and Jacquet, *Zeta Functions of Simple Algebras* (1972), proof of Theorem 3.4, printed pp. 39–42.

Work over a nonarchimedean local field with finite-dimensional central simple ambient and corner algebras. The ambient algebra is a topological ring carrying its module topology, the two corners carry their module topologies, and the ambient algebra and the unit groups of the ambient algebra and the corners carry Borel σ-algebras. Fix a compact open subgroup \(K\) of the ambient units, s-finite measures on \(K\), on the ambient units and on the diagonal units, and an additive Haar measure on the upper corner. Assume the following, for either the forward or the dual integral:

- the smooth functional on the induced representation is the integral over \(K\) of a locally constant kernel paired with the restricted section;
- the diagonal pairings of this kernel are jointly continuous;
- the reduced degree of the ambient algebra is the sum of the two corner degrees;
- the Iwasawa chart map pushes the product measure forward to \(c\) times the product of the measures on \(K\) and on the ambient units, with \(0 < c < \infty\).

`integrable_integral_zetaCompactKernel` then shows that absolute integrability of the triangular integrand times the shifted corner weight implies absolute integrability of the original shifted unit zeta integrand. The value of that integral is \(c^{-1}\) times the triangular integral. The reduced-degree sum is used in the upper substitution, and Fubini evaluates the remaining compact integral against the kernel for the functional.
