# Induction with a system of functions

`SystemInductionLaws` is a conditional measured version of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.7, lemma on p. 199 and refinement (12) on p. 203, for the system of II.1.9, p. 212. The point comparison uses II.1.9(4)–(6), pp. 210–211.

For the normalized constant term $c$ to the source Levi and a geometric distribution $\gamma$ there is a geometric distribution $\delta=c^*\gamma$ on the inducing Levi. With indices ordered by split components, the assertion is

$$I^\bot_m(\delta,B,x)=
\sum_l d_{\bot,\top}(m,l)\,I^l_\top(\gamma,B,x_l).$$

The test $x_l$ is the normalized constant term of $x$. The coefficient is the absolute Euclidean Jacobian of addition from $(A_\top\cap A_m^\perp)\oplus(A_\top\cap A_l^\perp)$ to $A_\top\cap A_\bot^\perp$, zero unless addition is an isomorphism. The distributions on both sides use the same fixed measure coordinates as the constant terms and measured presentations.

For the generator at $p$, write $\delta_p$ for its induction and $\phi_{p,x}$ for the sum of translated rows weighted by the scaled family induced to $A_m$. This family uses the exponents $i\Lambda(\rho)/2$ on the residue-normalized bases $|\alpha(t)-\alpha(t)^{-1}|_F$ and regular inverse-$\theta$ chamber sums at zero. The sum tends in general position to $I^\bot_m(\delta_p,B,x)$ and

$$|I^\bot_m(\delta_p,B,x)-\phi_{p,x}(t)|\le C_{p,x}d_p(t)^s$$

eventually, with $s>0$ independent of $p,x$ for the given charts.

The assumptions include ray support and root directions, finite descent, compact test splitting, lower chart compatibility and the upper chart hypotheses in `SystemInduction`. On the source and inducing Levis the measured generators agree with the charts, the characters are unitary and every orbit closure contains finitely many orbits. The scalar comparisons for the systems are conjugacy invariant. These assumptions leave the realization of the charts for a given group explicit.
