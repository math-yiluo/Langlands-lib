# Twisted change of variables on a radical quotient

`TwistedRadicalQuotientStatement` formulates a geometric input for
intertwining the twisted action. It concerns two parabolic charts with
equal embedded Levi morphisms and equal twisted Levi embeddings over a
nonarchimedean local field of characteristic zero. It uses the left quotient
in `StandardIntegral` and the measure convention of `ParabolicChart`.

Let $U_P,U_Q$ be the radicals and $H=U_P\cap U_Q$ inside $U_Q$. Take any
`RadicalMeasure` for this pair and write $\nu$ for its Weil measure on
$H\backslash U_Q$. For a twisted Levi point with coordinate $m$ let $a_m$
be its adjoint action on $U_Q$, and write $r_P(m),r_Q(m)$ for the two
positive chart roots. For each $u\in U_Q$ the statement asks for a
measurable equivalence $b$ satisfying
\[
 b(Hw)=H(a_m^{-1}(w)u),\qquad b_*\nu=\frac{r_Q(m)}{r_P(m)}\,\nu.
\]

The formula is an internal normalization condition motivated by the integral
in Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§1.9, p. 21. When moving the integration variable past a twisted Levi point
one encounters the inverse adjoint action. Its pushforward on the full
radical has factor $r_Q(m)^2$ by the chart convention. In the Weil formula,
an inverse adjoint factor $r_P(m)r_Q(m)$ on the intersection would leave
exactly the stated quotient factor, provided right translation preserves
the quotient measure. This explains why that ratio converts the source
normalization into the target normalization. The module states the quotient
law without proving it.
