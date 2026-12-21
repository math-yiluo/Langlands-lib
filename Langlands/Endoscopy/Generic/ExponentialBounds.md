# First-order estimates in exponential coordinates

`ExponentialBoundsStatement` gives the differential and norm hypotheses
used in `TwistedFiltrationStatement`. This is an internal calculus lemma
using the positive exponential radius of `HarmonicAnalysis.UnitConjugation`
and the multiplication in a Banach algebra. The strict derivative is the
one underlying `Tempered.ExponentialFactorStatement`.

Let $F$ be a nontrivially normed ultrametric field of characteristic zero,
$E$ a normed $F$-space and $A$ a Banach $F$-algebra. Take a topological
group $G$, a continuous linear embedding $i:E\to A$ and an injective
monoid homomorphism $\rho:G\to A$. Suppose $e$ is a partial homeomorphism
between open subsets of $E$ and $G$ with zero in its source and
$\rho(e(v))=\exp(i(v))$ there.

Then $e(0)=1$ and the strict derivative at $(0,0)$ of
$e^{-1}(e(x)e(y))-(x+y)$ is zero. In addition, near zero each of
$\lVert v\rVert$ and $\lVert\rho(e(v))-1\rVert$ is bounded by a constant
times the other. The hypotheses require no global continuity of $\rho$.
