# From uniform seminorm bounds to elliptic weight estimates

`Langlands.RealReductive.ellipticOrbitalWeightReduction` proves
`EllipticOrbitalWeightReductionStatement`. The hypothesis supplies a finite
list of mixed derivative Schwartz seminorms, independent of the compact subset
of the elliptic regular locus. It bounds conjugation integrals of nonnegative
compactly supported Schwartz tests by a multiple of their sum. For the
motivation from Harish-Chandra, *Harmonic analysis on real reductive groups I*
(1975), §17, Theorem 1, printed pp. 145–146, see
`EllipticOrbitalTemperedStatement`. The following argument is internal and
uses that hypothesis throughout.

## Positive majorants

Write $w_r=Ξ(1+σ)^{-r}$ on the zero group. If the powers in the list are
$s_i$, choose $r=\sum_i\max(0,s_i)$. Following the construction in
`SphericalXiWeightMajorants`, use the two-sided compact translate bounds of
$w_r$ and `exists_smoothing_majorants`. The resulting increasing sequence
of nonnegative smooth tests $f_j$ dominates $w_r$ pointwise in the sense that
for every $g$ some $f_j(g)\ge w_r(g)$. All mixed derivatives are continuous
and compactly supported, including the empty derivative, which gives compact
support of each real test. Each complexified test belongs to the Schwartz
space by compactness of the derivative supports.

The derivative indexed by $i$ has norm bounded by $b_i w_r$ independently
of $j$. Multiplication by $Ξ^{-1}(1+σ)^{s_i}$ costs at most the factor
$(1+σ)^{s_i-r}\le 1$ after canceling the weight, so its seminorm is at most
$b_i$. On a compact family where the hypothesis has constant $B$, monotone
convergence bounds the conjugation integrals of $w_r$ by $B\sum_i b_i$.
Applying this to singletons also gives integrability at every elliptic
regular point.

## Uniform truncation

On the reductive zero group the Cartan length agrees with the ambient length.
The exponential and compact subgroup restrict compatibly and the polar
formula uses the same algebra involution on both groups. The centralizer in
the zero group is compact by the definition of elliptic regularity, after
identification with its image in the ambient group. For every compact family
$C$ in the locus, `compactCentralizerLength` now gives
$σ(x)\le B'(1+σ(x^{-1}yx))$ uniformly for $y\in C$. Bounded length confines
$x$ to a compact set by norm comparison in polar coordinates. Thus for any
$N\ge 0$ some compact $K$ in the integration variable has
$σ(x^{-1}yx)\ge N$ whenever $x\notin K$ and $y\in C$.

For the given continuous complex function $f$, let $c_s$ be the real value
of its finite order-zero seminorm at $s$. The bound $|f|\le c_r w_r$ gives
integrability. Using the seminorm at $r+1$ outside $K$ improves the bound at
$x^{-1}yx$ to $c_{r+1}w_r(x^{-1}yx)/(1+N)$. If $M$ bounds the weight
integrals on $C$, the integrated tail is at most
$c_{r+1}\max(M,0)/(1+N)$. Taking $N=c_{r+1}\max(M,0)/ε$ makes this strictly
less than $ε$ for any $ε>0$.

Integration over $K$ is continuous in the parameter by joint continuity
and compactness. Uniform approximation therefore gives continuity on $C$.
The elliptic regular subspace is second countable and hence compactly
coherent, so continuity on every compact subset implies continuity on the
whole locus.
