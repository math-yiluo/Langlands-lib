# Descent and specialization for scaled root factors

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.9, p. 212, apply the induction lemma of II.1.7 and its refinement (12) to systems of functions. `ScaledCorrectionLaws` isolates the coefficient descent on pp. 199–200 and the specialization in (9)–(11), pp. 202–203. The scaled projection hypothesis comes from II.1.8(9), p. 208, in the setting of that formula. The product uses II.1.9(3), p. 209, and the family preceding (4), p. 210.

Let $A_k$ be the split components in a complete Levi interval ordered by inclusion. Put $a=A_\top$, $b=A_m$, $L=A_r\subseteq b$ and $V_L=\{\beta\in R:\operatorname{pr}_L\beta=0\}$, with orthogonal projections. On the finite set $T$ of centralizer roots assume $\rho(\beta)\in\mathbb R\beta$. `SupportedRays` requires each nonzero projection to $a$ to be a positive rational multiple of a restricted ambient root. On $P$ take

$$f_P(\Lambda)=\exp\left(\frac{i}{2}\Lambda\left(
\sum_{\beta\in T,\ \operatorname{pr}_a\beta>_P0}
\log u(\operatorname{pr}_a\beta)\operatorname{pr}_a\rho(\beta)\right)\right).$$

Positivity means membership in a positive rational ray through a restriction from $P$. The bases in the statement are arbitrary real functions with Lean's `Real.log`. For MW they are $|\alpha(t)-\alpha(t)^{-1}|_F$ for rational characters near one in general position, with the residue-normalized absolute value.

For a family on $V_L$ let $[\,\cdot\,]_{L,b}$ denote the zero value of the chamber sum on $b$ with inverse $\theta_Q(i\Lambda)$ factors. The limit is taken off the denominator walls. Here $\theta_Q$ is the product of the simple-root evaluations at $i\Lambda$ divided by their Euclidean Gram volume. Induction evaluates a fine chamber containing the positive roots of $Q$ on the parameter extended by orthogonal projection onto $b$. The first assertion is

$$[\operatorname{ind}_{a}^{b} f]_{L,b}=
\sum_k d_{r,\top}(m,k)[f]_{A_k,a}.$$

The coefficient is zero outside $r\le k$ or when the sum of $a\cap b^\perp$ and $a\cap A_k^\perp$ fails to be direct and equal to $a\cap L^\perp$. Otherwise it is the absolute Euclidean Jacobian of addition on those two summands.

For $b\subseteq c$, project $T$ to $c$, discard zero and sum the projected $\rho$ vectors over each fiber to obtain $\tau$. Use this data and a base $v$ on $b$ to form $g$. Assume
$u(\operatorname{pr}_a\beta)=v(\operatorname{pr}_b\beta)$ whenever $\operatorname{pr}_b\beta\ne0$ for $\beta\in T$. Then each fine chamber as above gives $g_Q$ on the extended parameter, and the induced coefficient equals $[g]_{L,b}$. This is a fixed-parameter implication. Obtaining the base agreement in a neighborhood requires the corresponding character calculation.
