# Bounds for corrected vectors from positive Haar measure

`PolynomialMassStatement` is an auxiliary measure criterion for the
extremal vectors of Arthur, *The local behaviour of weighted orbital
integrals*, (3.8), p. 239 and Corollary 4.3, p. 244. It uses the type of
polynomial estimates in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2 (3), pp. 187–189, in the form of
`UniformPolynomialMomentStatement`. The criterion is derived here to use
bounds on sets that vary with the central parameter. The module states it
without proof.

`PositiveMass l μ K W` means that eventually along $l$ the set of $z\in K$
where $c\le W(b,z)\le M$ has measure at least $\delta$, for fixed positive
$c,\delta$ and finite $M\ge c$. There is no assumption of a common set of
such $z$.

## Controlling evaluation

`PolynomialValueBoundStatement` bounds $|p(y)|$ for each fixed $y$ when
$\deg p\le D$ and $|p|\le M$ on a subset of a compact set $K$ of measure
at least $\delta>0$. When $p(y)\ne0$, the polynomial $q=p/p(y)$ is one
at $y$. A uniform negative moment estimate on $K\cup\{y\}$ bounds the
integral of $|q|^{-s}$ for some $s>0$. The zero set has measure zero.
On the indicated subset off the zero set the integrand is at least
$(|p(y)|/M)^s$. Thus for $0<\delta<\infty$ the integral bound $C$ gives
$|p(y)|\le M(C/\delta)^{1/s}$. The infinite lower bound cannot occur on
a compact set with Haar measure.

## Removing the denominator

In `RationalMassStatement` the input on a dense torus locus is
$\|f(b,z)\|=|u(b)d(b)|W(b,z)$ near one. Here $d$ is a product of primitive
wall factors nonzero on that locus, $u$ is continuous and nonzero at one,
and each coordinate of $f$ belongs to `TorusCancellation.space` with
degree bound $D$. Assume `PositiveMass`. At fixed generic $b$ near one,
divide each polynomial coordinate by the nonzero scalar $u(b)d(b)$ and
apply the evaluation bound. This gives an eventual upper bound for $W$ at
every $y$, including points outside $K$.

For the lower witness, first use these upper bounds on the entire open
coordinate space. By density and continuity, each coordinate of $f$ vanishes
on the first wall near one for fixed $y$. Apply `DivisionStatement` and
repeat, cancelling on the dense locus at each step. The ultrametric norm
of $u$ is constant near one. The remaining vector divided by $u(1)$ is
continuous in $(b,z)$ and has norm $W$ on the generic locus near one. If
this vector vanished on $\{1\}\times K$, compactness would force $W<c$
on all of $K$ for every sufficiently close generic $b$, contradicting the
positive measure bound. A nonzero value on $K$ supplies the fixed eventual
lower witness.

`OrbitMassStatement` applies this criterion with the chart Haar measure
to the norm of each corrected vector `V.factor ω b • w ω b z`. Multiplying
the raw numerator by this product of torus differences preserves the degree
in $z$. The result gives `V.Bounds w` with the whole coordinate space as
the open set. `V.Denominators w`, density of the generic locus and the
positive measure estimates remain hypotheses.
