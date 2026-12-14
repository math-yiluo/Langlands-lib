# Signed phases on the split tube for a limit of discrete series

For a topologically connected group satisfying `IsConnectedRealPoints`, `exists_limitCayleyWall` computes the numerator of a local regular trace density of a limit. It assumes a real rank-one wall, with compact inverse Cayley Cartan, and a regular choice of chamber for the split Cartan. The expansion holds for all sufficiently small displacements along the wall and every strictly positive displacement along the coroot.

Let $\lambda$ be the target parameter and $s=\lambda+\mu$ the regular seed supplied by the limit. Write $L_w(a)$ for `wallCayleyRate` applied to the split parameter associated to $a$. It restricts the inverse Weyl translate to the real split Cartan and transports it to the compact Cartan. For a logarithm $x$ of the wall point in that Cartan, the compact coefficient `limitWallCoefficient` is

$$
(-1)^q \left(\sum_{j\,s=L_w(s)}\det(j)\right)
\exp\big((L_w(\lambda)-\rho(\Delta))(x)\big).
$$

Here the sum `wallWeylSign` runs over the compact Weyl group, $q$ is half the dimension of the noncompact directions after removing the split component, and $\Delta$ is the chosen positive system. The split coefficient is `splitWallCoefficient` applied to these compact coefficients. It takes the difference with the reflected coefficient, scaled by the ratio of denominator derivatives times $i$, when the **seed** normal rate is negative. Otherwise it vanishes. The split exponential itself uses the target. Thus coinciding target exponents can retain distinct indices.

The formula follows from `hasLimitSplitWallFormula` and `wallShiftFactor_eq_phase`. To compare the two descriptions of a compact rate, `wallCayleyRate_chart` uses `inverseCayleyWeyl_apply` on the complexified Cartan and restricts back to the real directions. The chart is onto, so membership in the seed fiber identifies the full compact forms. Multiplication by the tensor phase adds $L_w(\lambda)-L_w(s)$ to the exponent before summing. Dominance of both summands and regularity of the seed identify its positive system with $\Delta$.
