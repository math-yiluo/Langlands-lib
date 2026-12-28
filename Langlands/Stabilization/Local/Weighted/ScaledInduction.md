# The perturbation sum for induction with a system

The definitions implement the direct approach in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.7, lemma and proof pp. 199–201 and (12) p. 203, in the system variant of II.1.9, p. 212. The scaled restrictions and their product are II.1.9(3), p. 209, and the family preceding (4), p. 210.

`ScaledInterval` retains the measured interval `D`, with top index the source Levi and bottom index the ambient group. It adds a root set $R$, centralizer roots $T_p$, vectors $\rho_p$ and rational character coordinates $\chi_p$ at each point. `Valid` asks that the interval exhaust the Levi flats under $a=A_\top$, that each nonzero restriction of $T_p$ be on a positive rational ray of an ambient restriction, and that vectors be parallel to roots.

For a chamber $P$, `family` uses the product over distinct positive restrictions $\alpha$ of

$$\exp\left(\frac{i}{2}\Lambda\left(
\sum_{\beta\in T_p,\ \operatorname{pr}_a\beta=\alpha}\operatorname{pr}_a\rho_p(\beta)
\right)\log|\chi_p(\alpha)(t)-\chi_p(\alpha)(t)^{-1}|_F\right).$$

The rational character is evaluated via the local exponential and the absolute value is residue-normalized. Write $V_r$ for the subsystem vanishing on $A_r$. `coeff` at $k$ takes the regular zero value of this family on $V_k$ at $a$. `induced` at $r\le m$ takes the regular zero value on $V_r$ after extending spectral parameters from $A_m$ by orthogonal projection and choosing fine chambers containing the coarse positive sets. Both zero values use inverse $\theta$ factors off the walls, with the product of simple-root evaluations divided by Euclidean Gram volume in $\theta$.

`phi` sums these induced coefficients times the translated rows `D.level` at the ambient group. `LowerChart` compares the interval above $l$ with a measured system for that Levi. It matches the generator, the split components and, after a change of torus parameters, the individual coefficients and translated rows evaluated on normalized constant terms. The new approach scale is bounded by a positive constant times the original scale. This constant may depend on the point and the Levi.
