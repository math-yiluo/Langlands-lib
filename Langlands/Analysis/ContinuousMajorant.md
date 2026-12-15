# Continuous majorants from local suprema

Let $R$ be an open relation containing the diagonal of a normal paracompact
space with a Borel measure positive on every nonempty open set. For an
arbitrary extended nonnegative function $b$, `localSupremum` is
$H(y)=\sup_{R(y,z)} b(z)$. Each strict superlevel set is open, since a
witness $z$ works on a neighborhood. Thus $H$ is measurable.

`exists_continuous_integrable_majorant` assumes that the integral of $H$
is finite. Around each point choose a neighborhood $W$ with $W\times W$
contained in $R$. The supremum of $b$ on $W$ is bounded by $H(y)$ at every
$y\in W$, and hence is finite by full support and almost everywhere
finiteness. This gives a local constant selection from the convex sets
of nonnegative reals between $b$ and $H$. A partition of unity produces
a continuous global selection $g$, integrable by comparison with $H$.

For a finite measure, `exists_continuous_square_integrable_majorant` uses
$\sqrt{g+1}$ to obtain a continuous square-integrable function at least
one whose square dominates $b$. This form allows growth estimates for
families of functions without any regularity assumption on their pointwise
supremum.
