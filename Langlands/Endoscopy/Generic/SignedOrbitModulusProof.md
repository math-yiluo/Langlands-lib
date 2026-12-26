# The trace argument for signed orbital distributions

The theorem `signedOrbitModulus` proves `SignedOrbitModulusStatement`.

The proof works in the matrix algebra $A=M_n(E)$ with the operator norm,
which is finite-dimensional and complete over $F$. Write $S$ for the
signed adjoint, $B$ for the trace form `signedTraceForm` and
$\rho:H\to A$ for $\iota$ followed by the inclusion of units. The
functional $\mathrm{tr}(u)=B(1,u)$ is the field trace of the matrix trace.
It is cyclic, invariant under $S$ by the isometry property in
`signedTrace`, and separates left factors by nondegeneracy of $B$.

By `signedTrace`, $S(g)=\theta(g)^{-1}$ for invertible $g$, where $\theta$
is the signed twist `glTwist`. So an invertible $u$ lies in the image of
$\rho$ exactly when $S(u)\,u=1$. Since the units are open, this gives the
local image equation near $1$. It also puts every unipotent solution into
the image, because a nilpotent plus one is a unit. The skew space is the
image of $i$, cut out by $S(u)+u=0$, the infinitesimal equation for form
matrix $1$. Equivariance of $i$ reads $i(j\cdot v)\,\rho(j)=\rho(j)\,i(v)$.

Conjugation through the two embeddings makes the action of $H$ on $T$
continuous, which is the first conclusion. Injectivity of $i$ makes the
action additive and compatible with scalars, giving the distributive
action needed below. For the rank equality, a map $d$ with
$i(d(v))=[i(x),i(v)]$ satisfies $\mathrm{ad}(i(x))\circ i=i\circ d$. The
range of the left side is the image of the range of $d$ under the
injective map $i$, so the two ranks agree.

Unimodularity of every stabilizer is `traceStabilizerUnimodular` with
form matrix $1$, the additive map $S$, the embedding $\rho$ and the
functional $\mathrm{tr}$. Now let $i(x)$ be nilpotent. The trace
functional vanishes on nilpotents by the matrix trace identity, so
`skewConjugation` gives, for each $t\in F^\times$, an element $j$ with
$\rho(j)\,i(x)=t^2\,i(x)\,\rho(j)$. Equivariance and injectivity of $i$
turn this into $j\cdot x=t^2x$. Then `traceModulus` gives `OrbitModulus`
with the commutator rank `signedOrbitDimension`. For a quotient orbital
distribution, `QuotientOrbital.descend` gives the support as the orbit
closure, and `orbitScaling` gives square homogeneity of that rank.
