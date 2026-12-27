# An orbit chart from a unipotent density

`densityChart` proves `DensityChartStatement` from
[DensityChart](DensityChart.md). The construction is
`DensityData.nonempty_coordinates_of_section`. It produces
`DensityData.Coordinates` from `MeasurableDiagonal.DensitySectionStatement` of
[DensityCouplingMeasurableDiagonal](DensityCouplingMeasurableDiagonal.md),
used with the unipotent variable and the auxiliary variable in the same
universe. The theorem
`densityChart_of_section` records this reduction, and `densityChart`
applies it to the second component of `MeasurableDiagonal.densityCoupling`,
the proof of `MeasurableDiagonal.DensityCouplingStatement` in
[DensityCouplingProof](DensityCouplingProof.md).

Fix data $A$ over a radical orbit with unipotent radical $N$. Write
$\nu, dx$ for its two measures on $X$, $\tau$ for the measure on $Z$, $T$
and $K$ for the two sets of finite measure and $d$ for the density.

## A measurable diagonal

`MeasurableDiagonal.DensitySectionStatement` asks for a measurable diagonal in $X\times X$,
that is, a `MeasurableEq` instance on $X$. The theorem
`DensityData.measurableEq` supplies it. The field $F$ is Hausdorff and second
countable by `LocalFieldTopology.t2Space` and
`LocalFieldTopology.secondCountableTopology`, and it carries its Borel
structure. Hence the finite power $F^{\iota}$ of the coordinates has a
closed, thus measurable, diagonal. The point $w=e^{-1}(0)$ provides
$z_0\in Z$ and $n_0\in N$, and the map $x\mapsto e((x,z_0),n_0)$ is
measurable and injective. The diagonal of $X$ is the preimage of the
diagonal of $F^{\iota}$ under the product of this map with itself.

## The section set and the joint measure

Apply `MeasurableDiagonal.DensitySectionStatement` to $\nu$, $dx$, $\tau$,
$T$, $K$ and $d$. The data give the equality of total masses, the
measurability and finite measure of $T$ and $K$, the measurability of $d$,
its countable range and bound on $T$, and the density identity.
The field `sections` gives either $\tau(\{z\})=0$ for every $z$ or
$d(x)=\tau(K)$ for every $x\in T$.
The result gives a measurable set $B\subseteq T\times K$ and a measure
$\pi$ on $X\times(X\times Z)$ with marginals $\nu$ and $dx\otimes\tau$
such that for $\pi$-almost every $(x,(x',z))$
$$
x\in T\iff (x',z)\in B,\qquad x\in T\implies x=x'.
$$
The coordinates use this $B$ and this $\pi$, and these two properties are
the fields `joint` and `agree`. The section volumes and the projection
identity of `MeasurableDiagonal.DensitySectionStatement` are not needed.

## Measure-theoretic fields

The first projection takes $\pi$ to the sigma-finite measure $\nu$, so
`SigmaFinite.of_map` makes $\pi$ sigma-finite. The first projection is
measure preserving, hence quasi-measure-preserving, and
`QuasiMeasurePreserving.ae` pulls back the almost sure compatibility of
$\xi(x)$ from $\nu$ to $\pi$. No measurability of the compatibility
condition is required.

For the coordinate measure, `MeasurePreserving.prod` applied to the second
projection and the identity of $N$ shows that
$((x,(x',z)),n)\mapsto((x',z),n)$ takes $\pi\otimes du$ to
$(dx\otimes\tau)\otimes du$. Composing with the measure preserving
equivalence $e$ of $A$ gives additive Haar measure.

## The coefficient

The new coefficient at $w$ is $1_B(x',z)\,\kappa(x')$, where
$e^{-1}(w)=((x',z),n)$. It is measurable as the indicator of the measurable
set $B$ applied to the measurable function $(x',z)\mapsto\kappa(x')$,
composed with the measurable first component of $e^{-1}$. Let $L$ bound
$\|\kappa\|$ on $T$. On $B$ the point $x'$ lies in $T$ because
$B\subseteq T\times K$, so the coefficient has norm at most $L$. Off $B$
it vanishes. Thus $\max(L,0)$ bounds it everywhere, in particular on $W$.

## The support identity

Take $b$ sufficiently close to one within `positions F S` as in the
support field of $A$, and take any $y$. Pulling back along the first
projection, the statement for
$\nu$-almost every $x$ holds at the first coordinate of $\pi$-almost every
$p=(x,(x',z))$. Intersect with the agreement set and fix such a point.
For almost every $n\in N$ the two clauses of the support field hold at $x$.
Since $e^{-1}(e((x',z),n))=((x',z),n)$, the new coefficient at
$e((x',z),n)$ equals $1_B(x',z)\,\kappa(x')$.

If $x\notin T$, the test vanishes. By agreement $(x',z)\notin B$, so the
coefficient at $e((x',z),n)$ vanishes and the right side is zero, both on
$W$ and off $W$.

If $x\in T$, then $(x',z)\in B$ and $x=x'$, and $z\in K$ since
$B\subseteq T\times K$. The second clause at this $z$ gives the test as
$1_W(e((x,z),n))\,\kappa(x)\,u(b,y,e((x,z),n))$. Here $(x,z)=(x',z)$ and
the coefficient at $e((x',z),n)$ is $\kappa(x')=\kappa(x)$, so the test
equals $1_W(w)\,\varphi(w)\,u(b,y,w)$ at $w=e((x',z),n)$, where $\varphi$
is the new coefficient. This is the support field of the coordinates.

For any degree bound $D$, `DensityData.Coordinates.chart` turns these
coordinates into an `OrbitChart`. It uses the original test on the first
projection and the map $((x,(x',z)),n)\mapsto e((x',z),n)$ for the Haar
coordinates. The polynomial index set is empty.
