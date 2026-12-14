# Partial sums of orders and the torus norm

`SimilitudeModel.HasPositiveOrders` requires each component of the diagonal orders to have nonnegative initial sums and total zero. This condition permits testing antidominance after taking a norm in the descent argument for Labesse (1990), Proposition 9.

The logarithmic absolute value of an antidominant character is nonnegative on such torus elements. In the matrix chart, `exists_mu_eq_sum` writes the parameter as a sum over components and positions. In each component the coefficients are decreasing in the weak sense, by the positive entry inequalities. Summation by parts gives a sum of products of initial sums and successive coefficient differences. The boundary term vanishes by the total order condition.

The condition is closed under multiplication, and the cyclic action permutes the rows of orders. Thus the ordered product defining the norm satisfies the same condition upstairs. A sum of diagonal orders is nonnegative in every component exactly when the corresponding product of diagonal entries is integral. Extension of coefficients reflects integrality, so the partial sum inequalities hold downstairs. Applying this comparison to the full product and its inverse gives zero total order downstairs as well.
