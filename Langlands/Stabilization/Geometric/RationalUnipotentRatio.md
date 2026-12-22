# The orbital ratio of a rational unipotent lift

`RationalUnipotentRatioStatement` applies the change of lift in Arthur,
*A stable trace formula I. General expansions*, §1, pp. 18–19, (1.4), to
the central unit orbits of §2, pp. 29–30, (2.6). It concerns the measure
factor of an individual representative in that sum.

Let $x$ be a rational representative in a component of a global $K$-group
with semisimple part $s$, as in `Descent.RationalOrbit`. Suppose its
orbital class modulo $Z_S$ has basis index in $\Gamma_{\mathrm{unip}}$.
Take levels hyperspecial outside $S$ and suppose that $\zeta_v$ is
trivial on elements of compact subgroups outside $S$. The orbit data
include the archimedean places in $S$.

Then $u=s^{-1}x$ is unipotent and $u_S$ belongs to the height domain.
Given a nonzero regular right invariant measure $m$ on the centralizer
quotient for $x_S$, the same measure exists on the quotient for $u_S$.
For every such choice $m'$, expressed by `HEq m'.ν m.ν`, one has
\[
 O_{u_S,m'}(f)=O_{x_S,m}(f)
\]
for all tests. For each $a\in\mathbb C^\times$ the orbital ratio
condition for $x_S,m$ is equivalent to that for $u_S,m'$ at the same
class and with the same $a$. This includes integrability on the test
space. Choosing a normalization of the measures, establishing existence
of a ratio, and computing the other factors in (2.6) are separate issues.
