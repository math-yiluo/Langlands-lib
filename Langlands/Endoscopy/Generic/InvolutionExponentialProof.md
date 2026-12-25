# Proof of compatible exponential coordinates

`involutionExponential` proves
[`InvolutionExponentialStatement`](InvolutionExponential.md) in the
universes of the statement.

**The ambient chart.** Since the exponential series of $A$ has positive
radius of convergence (`exponentialPositiveRadius`), the exponential has
strict derivative the identity at zero. After composition with the
continuous linear equivalence $i$, the map $y\mapsto\exp(i(y))$ has strict
derivative $i$ at zero, so the inverse function theorem provides an open
partial homeomorphism near $0$. Compose it with the local inverse of the open
embedding $\rho$. Intersect the resulting source with the preimage under $i$
of the convergence ball of the exponential series, and intersect this open
set with its image under the reflection $r(m,t)=(-m,t)$. The restriction $e$
still contains zero in its source, its source is $r$-stable, it satisfies
$\rho(e(y))=\exp(i(y))$, and it sends zero to the identity by injectivity
of $\rho$.

**The two equivariance calculations** use the convergent series. A unital
continuous linear anti-homomorphism takes powers to powers by induction.
Thus for $\sigma x=-y$ with $x,y$ in the convergence ball, one gets
$\sigma(\exp x)\exp y=\exp(-y)\exp y=1$ by the addition formula for
commuting elements. Applying this with $x=i(z)$ and $y=i(rz)$ and the
hypothesis $\sigma\rho(g)=\rho(\theta(g)^{-1})$ identifies $\theta(e(z))$
with $e(r(z))$ after cancelling through $\rho$. Likewise $ax=ya$ gives
$ax^n=y^na$ term by term, whence $a\exp x=\exp y\,a$. Taking
$a=\rho(g)$, $x=i(y)$ and $y=i(w)$, and cancelling through $\rho$, gives
$e(w)=g\,e(y)\,g^{-1}$ for every pair of points $y,w$ of the source with
$i(w)=\rho(g)i(y)\rho(g^{-1})$.

**The fixed chart.** The open partial homeomorphism from $T$ to $H$ has
source $\{v:(0,v)\in e.\mathrm{source}\}$ and target
$\iota^{-1}(e.\mathrm{target})$. Its forward map lifts $e(0,v)$ through
$\iota$, which is possible by the fixed point criterion since
$\theta(e(0,v))=e(0,v)$. Its inverse takes the second component of
$e^{-1}(\iota(j))$. Injectivity of $e$ on its source makes the pair
$e^{-1}(\iota(j))$ equal to its reflection, so its first component vanishes
by additive torsion freeness of $M$, a vector space over a field of
characteristic zero. These formulas give the two inverse identities, and
continuity follows from the embedding property of $\iota$. Finally,
restricting the inverse chart to the given open neighborhood $V$ and
inverting back gives a chart with target contained in $V$; it still sends
$0$ to $1\in V$.
