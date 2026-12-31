# Eventual linearity of orbital sums in a contracting chart

Let $G$ be a locally compact, Hausdorff, $\sigma$-compact topological group
with its Borel measurable space, and $\theta$ a topological automorphism.
Let $T$ be [twisted transfer data](../Tempered/CycleDescentStatement.md)
normalized against a measure on $G$. Assume that the twisted orbit of
every representative $\delta_{ij}$ of $T$ is closed. For a Schwartz–Bruhat
test $f$ on $G$ put

$$
 Z_i(f)=\sum_j T.\mathrm{factor}(i,\delta_{ij})
    \int_{G_{\delta_{ij},\theta}\backslash G}
     f(g^{-1}\delta_{ij}\theta(g))\,d\dot g,
$$

using the quotient measures in $T$. `ChartLinearStatement` gives a
family of algebraic distributions with these values on all tests.

Take a finite-dimensional space $X$ over a nonarchimedean local field
$F$ with its module topology and an open partial homeomorphism $e$ from
$X$ to a Hausdorff space $H$ defined at zero. Let $L$ be any complex
linear map from tests on $H$ to tests on $G$. For any degree $d$ and
sequence of units $t_n$ tending to zero in $F$, the evaluations

$$
 x\longmapsto Z_i\big(L(\mathrm{chartTransport}_e
                 (\mathrm{regularDilation}_d(t_n)x))\big)
$$

satisfy [EventuallyLinear](TailCosets.md). For each two tests and pair
of coefficients, the linearity identity holds for all sufficiently large
$n$ simultaneously for all $i$.

This supplies the eventual linearity used in
[PrincipalCosetsStatement](PrincipalCosets.md). With the identity twist
and $L$ the identity it applies to [ordinary sums](OrdinaryRows.md).
With $L=P(u)$ it applies to the [tensor lift](TwistedIsolation.md).
The ingredients are integrability on closed orbits in
[TwistedOrbitHomeomorph](../../TraceFormula/TwistedOrbitHomeomorph.md)
and contraction of supports in [GermDilationProof](../Tempered/GermDilationProof.md).
The closedness of the orbits remains a geometric hypothesis.
