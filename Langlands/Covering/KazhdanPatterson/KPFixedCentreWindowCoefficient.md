# Coefficients in a degree window

`kpWindowCoefficient o k π ℓ v` restricts the function sending $g$ to
$\ell(\pi(g)v)$ to degrees in $[0,k)$ and extends by zero. Here the degree is
the integer represented by $o(g)$, and $\ell$ lies in the smooth dual. This is
the forward coefficient used before conjugation in a compact test on a cover.
The construction adapts the determinant cutoff and Jacquet argument of
`Langlands.BaseChange.SupercuspidalCutoffCoefficient` to a general group and a
forward action.

For a continuous degree map and smooth representation the cutoff is locally
constant, since both the integer degree and the coefficient are locally
constant. For compact support it suffices that the restriction to $\ker o$
have compactly supported smooth dual coefficients. The dual vector remains
smooth on restriction. In each nonempty degree fibre choose $t$ of that
degree. For $g$ in the fibre the value is the coefficient at $gt^{-1}$ of
the vector $\pi(t)v$. The right translates of the resulting compact supports
cover the nonzero set, and only finitely many degrees occur.

Under these hypotheses, restriction to $xNy$ for a closed
subgroup $N$ gives an integrable function of $u\in N$ via $xuy$, for any Haar
measure on $N$. Suppose also that $N\subseteq\ker o$, the Haar measure is right
invariant, and the Jacquet coinvariants for $N$ vanish. The window is then
constant along $xNy$. Outside it the integrand vanishes. Inside it, integrating
$\ell(\pi(xu)w)$ defines an invariant linear functional in $w$, with integrability
obtained by using the cutoff for $\pi(y^{-1})w$. Right invariance makes the
functional factor through the zero coinvariants. Evaluating at $w=\pi(y)v$
proves `integral_kpWindowCoefficient_eq_zero`.
