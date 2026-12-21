# Controlling corrected vector norms by positive Haar measure

`polynomialMass` proves all three parts of `PolynomialMassStatement` in
[PolynomialMass](PolynomialMass.md). The key distinction is between the
points where the two-sided estimate holds, which may depend on the torus
parameter, and the single point needed for the eventual lower bound.

## Bounding a polynomial at a prescribed point

Fix $y$, possibly outside $K$. In `polynomialValueBound` apply
`uniformPolynomialMoment` from [PolynomialMomentsProof](PolynomialMomentsProof.md)
with degree bound $D$, compact set $K\cup\{y\}$ and lower threshold $1$.
This gives $s>0$ and $C<\infty$ such that every polynomial $q$ of degree
at most $D$ with $q(y)=1$ is nonzero almost everywhere and satisfies

$$
\int_{K\cup\{y\}} |q(z)|^{-s}\,d\mu(z)\le C.
$$

Choose $\varepsilon>0$ so small that
$C<\varepsilon^{-s}\delta$. This works in the extended nonnegative reals
for every $\delta>0$, including $\delta=\infty$. We claim that
$B=M/\varepsilon$ works for every $p$ in the statement. Otherwise
$|p(y)|>B$, and $q=p(y)^{-1}p$ has the required degree and value at $y$.
On the measurable set $S=\{z\in K:|p(z)|\le M\}$ we have
$|q(z)|\le\varepsilon$. Off its null set of zeros, $q$ therefore satisfies
$|q(z)|^{-s}\ge\varepsilon^{-s}$ on $S$. The integral is at least
$\varepsilon^{-s}\mu(S)\ge\varepsilon^{-s}\delta>C$, a contradiction.

## Cancelling the denominator and fixing the point

For `rationalMass` write $d(b)=u(b)\prod_j(b^{\alpha_j}-1)$. Near one on
the dense locus $T$, $d(b)$ is nonzero. For each such $b$ the vector
$v_b(z)=d(b)^{-1}f(b,z)$ has norm $W(b,z)$. By `space_specialize`, each
coordinate of $v_b$ is a polynomial of degree at most $D$ in $z$. This
follows by induction on the span defining `TorusCancellation.space`, since
specialization of a character simply multiplies a polynomial by a scalar.
The set where $c\le W(b,z)\le M$ inside $K$ lies in the $M$-sublevel set
of every coordinate. Thus at any fixed $y$ the same $B$ bounds every
coordinate for all sufficiently close $b$ in $T$, and hence bounds the
supremum norm $W(b,y)$.

Use these pointwise bounds on the whole open coordinate space in
`polynomialNorm_of_walls` from [TorusCancellationProof](TorusCancellationProof.md).
That theorem divides out the primitive walls successively and absorbs the
locally constant norm of the unit. It gives a vector $g$ with coordinates
in the same space such that eventually on $T$, for all $z$,
$W(b,z)=G(b,z):=\|g(b,z)\|$. The function $G$ is jointly continuous by
`space_continuous_uncurry`, since each generator is a product of a
continuous character in $b$ and a polynomial in $z$.

`PositiveMass.exists_lower_of_continuous` gives the fixed witness.
If $G(1,z)<c$ for every $z\in K$, compactness and joint continuity give a
single neighborhood of one on which $G(b,z)<c$ for **all** $z\in K$.
Density ensures that the filter of approaches in $T$ is nontrivial. We can
therefore choose $b$ there satisfying both the norm identity and the mass
bound. Positive measure gives a point of $K$ with $W(b,z)\ge c$, a
contradiction. Hence some $y\in K$ satisfies $G(1,y)\ge c$. For any
$0<d<c$, continuity at $(1,y)$ now gives $W(b,y)\ge d$ eventually on $T$.

## Corrected extremal vectors

For each index $\omega$, `orbitMass` takes the numerator from
`V.Denominators w` and multiplies every coordinate by `V.factor ω b`.
By `multiplies_factor` from [ExtremalCoordinatesProof](ExtremalCoordinatesProof.md),
this product of powers of symmetric character differences preserves the
space with degree bound $D$. The new numerator has norm
$|d(b)|\,\|V.\mathrm{factor}(\omega,b)\,w_\omega(b,z)\|$ on the required
locus near one. Apply `rationalMass` with the chart Haar measure, compact
set and the estimate from `V.Mass w`. Taking the whole coordinate space
as the open set gives `V.Bounds w`. The density, denominator and mass
hypotheses are retained throughout this application.
