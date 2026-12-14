# Weight multiplicities of a lowest-weight Verma module

Let $X_0$ be a regular element of a compact Cartan $\mathfrak t$ and let
$\Delta$ consist of the roots whose imaginary parts are positive at $X_0$.
For the lowest-weight Verma module of `CompactCartanLowestVerma`,
`compactCartanLowestVerma_weight_formula` gives finite weight spaces and

$$\dim V_\chi=\operatorname{blattnerPartitions}
  (\Delta,\chi-(\lambda+\rho(\Delta))).$$

Here all positive roots contribute. This formula applies to every parameter
$\lambda$ and weight $\chi$ on the real Cartan.

Use a sorted root basis for the opposite chamber, defined by $-X_0$. The
real weight used to sort the basis is $-\operatorname{Im}\alpha(X_0)$. Thus
the indices of negative real weight correspond bijectively to $\Delta$.
The basis contains a vector for each root, and its nonzero weights have no
repetition. Complex-linear extension of weights is injective by evaluation
on the real Cartan. `verma_partition_formula` therefore gives the result
with generating weight $\lambda+\rho(\Delta)$.

`compactWeightEquiv` transfers complex-valued real Cartan forms to
complex-linear forms on the Cartan inside the compact Lie algebra. To see
surjectivity, first restrict a complex-linear form to the real Cartan.
Extending it recovers the original form by `complexCartan_ext`. Then use
the identification `complexCartanInKEquiv` of the two complex Cartans.
Testing weight equations along this identification shows that the compact
Lie algebra restriction has the same weight spaces. This gives
`compactCartanLowestVerma_restricted_weight_formula` for use in relative
cohomology.
