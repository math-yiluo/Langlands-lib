# The base member in the support expansion of a special quotient

In the calculation of ordinary support for Appendix C.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, the two ends of a segment appear in a specific order. This derived identity determines which end the Bernstein–Zelevinsky derivative sees in the coordinates of special quotients.

Let $\Delta$ have length $m$, with members $\rho_i$ numbered from zero. Put $c_q=\sum_{0\le i<q} e_{\rho_i}$ in the free abelian group on supercuspidal data. This is `initialDegree`. Write $S_q$ for the special quotient of the terminal segment after removing $q$ terms, with $S_m=1$. For the support expansion $\mathcal E$ of the total derivative, `expansion_special` proves

$$
 \mathcal E(S_0)=\sum_{q=0}^{m} S_q e^{c_q}.
$$

Indeed `segmentQuotientCuspidalSupport` identifies the support of each nonempty term. Splitting the range of members at $q$ shows that subtracting the terminal support leaves $c_q$. Applying the inverse support twist to the formula `gradedDerivative_special` now gives the displayed sum, including its unit term.

Summing the entries of $c_q$ gives $q$, so $c_q=e_\rho$ holds exactly when $q=1$ and $\rho$ is the base member. Extract this coefficient on each variable, using the unit for a segment of length one. The product rule of `supportDeletion_mul` and induction on polynomials extend the computation to every $x$. Thus `supportDeletion_special` gives

$$
 \delta_\rho S(x)=S(\partial_{\mathrm{base},\rho}x),
$$

where $S$ evaluates at special quotients. The identity concerns the coefficient of the support expansion. Its proof does not assume a Jacquet product formula for general induced representations.
