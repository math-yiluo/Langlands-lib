# Exponential coordinates for an involution and its fixed group

`InvolutionExponentialStatement` supplies the pair of charts used in
`ExponentialFiltrationStatement`. It is a local consequence of the positive
exponential radius in `HarmonicAnalysis.UnitConjugation.ExponentialChart`
and the strict inverse function theorem.

Let the base be a nontrivially normed ultrametric field of characteristic
zero. Suppose a group $G$ embeds openly and multiplicatively in a complete
normed algebra $A$ by $\rho$, and a group $H$ embeds topologically by
$\iota$ with image the fixed points of an automorphism $\theta$ of $G$.
Assume a continuous linear unital anti-homomorphism $\sigma$ of $A$
satisfies $\sigma(\rho(g))=\rho(\theta(g)^{-1})$. In a given continuous
linear identification $i:M\times T\simeq A$ with complete normed spaces,
assume that $-\sigma$ acts by the reflection $r(m,t)=(-m,t)$.

There is an open partial homeomorphism $e$ from $M\times T$ to $G$ sending
zero to the identity. On its reflection-stable source it satisfies
$\rho(e(y))=\exp(i(y))$ and $\theta(e(y))=e(r(y))$. If both $y,w$ are in
that source and $i(w)=\rho(g)i(y)\rho(g^{-1})$, then
$e(w)=g e(y)g^{-1}$. This asserts equivariance only where both coordinates
lie in the chart.

For every open identity neighborhood $V$ in $H$, there is an open partial
homeomorphism $f$ from $T$ to $H$ sending zero to the identity with target
contained in $V$. For every $v$ in its source, $(0,v)$ belongs to the
source of $e$ and $\iota(f(v))=e(0,v)$. This restriction uses that the
fixed subspace of the reflection is precisely $\{0\}\times T$.
