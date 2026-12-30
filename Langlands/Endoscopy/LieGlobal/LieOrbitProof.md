# Proof of rational orbit unfolding

Write $F_X(g)=f(\operatorname{Ad}(g^{-1})X)$. The coordinate formula
`lieRow_adjoint` and continuity of the adjoint row matrix make each
$F_X$ continuous. Naturality of the adjoint action gives
$F_X(ag)=F_{\operatorname{Ad}(a^{-1})X}(g)$ for principal $a$.

Fix $X=r(b)$. For each $Y$ with $\pi Y=b$ choose $a_Y\in G(k)$
with $\operatorname{Ad}(a_Y)X=Y$. `orbit_transversal` proves that the
images of $a_Y^{-1}$ represent the left cosets of $\Gamma_X$ in
$\Gamma$ exactly once. Indeed $\gamma a_Y$ stabilizes $X$ precisely when
$Y=\operatorname{Ad}(\gamma^{-1})X$.

Let $D$ be the chosen measurable fundamental domain for $\Gamma$.
Translates $a_Y^{-1}D$ give a fundamental domain for $\Gamma_X$.
The sum of the norms over the fibre is bounded by the full absolute
sum. `unfold_orbit` uses `EisensteinConstantTerm.integral_unfold`
with this finite lower integral to establish integrability on
$\Gamma_X\backslash H$. Then `MeasureTheory.integral_tsum` identifies
its integral with $\sum_{\pi Y=b}\int_D F_Y$.

`lieThetaDescent` supplies the two pointwise sums on $D$ and identifies
them with the pullbacks of the quotient functions. By the quotient
measure formula, the absolute sum is integrable on $D$. Dominated
convergence now sums $\int_D F_Y$ over all rational vectors.
`HasSum.tsum_fiberwise` groups the resulting series by $\pi$ and the
single-orbit calculation gives the asserted sum.
