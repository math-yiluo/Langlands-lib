# Composition of convergent same-Levi intertwining integrals

`SameLeviIntegralCompositionStatement` isolates the integration step for the
unnormalized operators in the p-adic application of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and
Appendix A.6. The archimedean case is separate. This is a derived statement.
The product law on an additive triple of parabolics enters the same-Levi
argument through `PadicSourceGalleryStatement`. Here we work at a parameter
where the three operators have integral formulas.

Let $G$ be a locally compact nonarchimedean group, $M$ a closed subgroup,
$\pi$ a smooth complex representation of $M$, and $S$ a set of parabolic
decompositions with Levi $M$. Take $P,Q,R\in S$ and a natural-valued function
$d$ on pairs of parabolics with $d(P,R)=d(P,Q)+d(Q,R)$. Write
$X_{AB}=(N_A\cap N_B)\backslash N_B$ and use the Borel measurable spaces.
The measures $\mu_{AB}$ satisfy `LeviParabolic.MeasuresCompatibleOn S d μ`.
In particular, for continuous nonnegative left $N_P$-invariant functions
the integral on $X_{PR}$ agrees with the iterated integral on $X_{QR}$ of
the integral on $X_{PQ}$, with integrand evaluated at $xy$ for the inner
variable $x$ and outer variable $y$, whenever the indicated functions
descend. Assume right $N_Q$-invariance of $\mu_{PQ}$ and left $N_P$-invariance
of every section of the normalized induction from $P$.

Let $J$ be a family of intertwining maps. For $(A,B)$ equal to $(P,Q)$,
$(Q,R)$ and $(P,R)$, require `A.Realizes B π (μ A B) (J A B)`. This means
that at every $g\in G$ and on every section $f$, the integrand $f(xg)$
descends to $X_{AB}$ and its weak integral against $\mu_{AB}$ is
$(J_{B|A}f)(g)$, with absolute convergence on each smooth dual test.
The conclusion is

$$J_{R|P} f=J_{R|Q}(J_{Q|P} f).$$

The statement assumes convergence and measure compatibility. The extension
from an open comparison region to a dense open set for meromorphic families
is treated separately by `SameLeviProductContinuationStatement`.
