# Uniform multiplier estimates on tails

Arthur, *A stable trace formula I*, pp. 37–38, (3.3), bounds the sum of
absolute values beyond a positive radius by a constant times the product
of exponential growth in the support radius and a supremum of the
transform. Proposition 10.5, p. 142, uses this estimate under finite
linear combinations.

For one fixed original test, write $B(t,g)$ for the evaluation at radius
$t$ after multiplication by $g$. `Estimate ρ B` asks for a single
`Envelope` with constants $C\ge 0$, $k>0$, $r\ge 0$. It requires finite
support on each bounded nonnegative interval uniformly in the multiplier.
For each positive $R,N$ and `BoundedTest ρ N g`, `Envelope.tail` bounds
every finite subsum of $\sum_{t>R}|B(t,g)|$ by $C e^{kN} U$. Here $U$
can be any positive upper bound on the Fourier–Laplace transform over
`HermitianStrip ρ r` with imaginary norm at least $R$. This presentation
uses the Hermitian parameter model of `HermitianStrip` and avoids
choosing a supremum on a possibly empty set. Application to a group
requires relating that model to its parameter space and specifying the
multiplier action.

`Envelope.abs_sum` maps finite subsets of the open ray to finite subsets
of the line. The bound on their nonnegative sums gives summability and
the same bound on the infinite sum. To add two estimates, enlarge their
growth exponents and strip widths to the respective maxima. A bound
valid on the larger strip restricts to each smaller strip. The finite
truncation sets can be united, and the triangle inequality adds the two
constants. Multiplication by a scalar multiplies the constant by its
norm. Subtraction and finite sums follow from these operations.
