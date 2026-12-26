# Absorbing polynomial growth in a Jacquet integral

This is an internal estimate for the induction in stages used in the generic comparison of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. The proof uses the contracting flow and the shell estimate from `OppositeXiIntegrability`.

`OuterDecay.log_scale` gives constants $A,B$ such that on the opposite radical
$$
\log s(n)\le A\rho_P(H_P(n))+B,
$$
where $s$ is the algebraic scale. Conjugation by one backwards step adds at most a fixed constant to the log scale, by submultiplicativity. Take the first integral time when the forward orbit reaches the compact logarithm ball. At positive entry time the shell estimate bounds that time by an affine function of $\rho_P(H_P(n))$, and compactness bounds the terminal log scale. For points already in the ball use compactness directly on the difference of the two sides without $B$.

For a Jacquet cell with opposite radical and compact long representative $k$, write $n^{-1}k=k(k^{-1}nk)^{-1}$. Left compact invariance of height and submultiplicativity give `log_scale_cell` with an adjusted constant. Thus `absorbs_power` bounds $|\exp(-\eta H_P(n^{-1}k))|s(n^{-1}k)^m$ for $\eta=m A\rho_P$.

`PolynomialInnerEvaluations` asks for holomorphy on the radius two disk and a polynomial bound at outer parameter zero. Its order may depend on the inner direction but must work for every flat section. The multiplicative constant may depend on that section. `PolynomialInnerEvaluations.bounded` transports the given section to zero and uses `level_transport` to recover the exponential factor at the chosen shift. This proves `BoundedInnerEvaluations` under the polynomial estimate. It does not establish the estimate itself.
