# Convergence of finite Paley–Wiener truncations

`PW.paleyWienerProjection` proves `PW.PaleyWienerProjectionStatement`,
the coordinate splitting and approximation used in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), IV.2.2,
printed pp. 445–447. It assembles the five lemmas below.

## Splitting

`Data.isClosed_supported` writes `P.supported s` as the intersection of
the zero sets of the evaluations `P.eval i w` at all points $w$ of all
coordinates $i\notin s$. Each evaluation is a continuous linear functional,
so the intersection is closed.

`Data.project_add_compl` shows that `P.project s f + P.project sᶜ f = f`
by comparing each coordinate: exactly one of the two projections keeps
it. `Data.isCompl_supported` deduces that the two supported subspaces are
complementary. Their sum is everything because the two projections give a
decomposition of every family, and their intersection is zero because a
family supported both in $s$ and in its complement vanishes in every
coordinate.

## Convergence of finite truncations

`Data.sum_project_singleton` shows that for a finite set $t$ of indices
the sum of the singleton projections `P.project {i} f`, $i\in t$, equals
`P.project t f`.

Write $d(i)$ for `P.size i`. The degree $N$ weight at radius $r$ is
$(1+d(i)+\|w\|)^N e^{-r\|\operatorname{Re} w\|}$, so the ratio of the
weights in degrees $N+1$ and $N$ is $1+d(i)+\|w\|$.

`Data.tendsto_projectStage` proves, under `P.FiniteSublevels`, that for a
family $f$ in the stage of radius $r$ the truncations
`P.projectStage t r f` converge to $f$ along the finite sets $t$ ordered
by inclusion. It checks the criterion for convergence in a topology
given by seminorms, one full seminorm at a time. Fix $N$ and
$\varepsilon>0$, put $\delta=\varepsilon/2$ and let $K$ bound the weighted
values of $f$ in degree $N+1$. By the finite sublevel hypothesis the set
of $i$ with $d(i)\le K/\delta$ is finite. Take any finite $t$ containing
it. On a coordinate in $t$ the error is zero. At any point $w$ of a
coordinate $i\notin t$ we have $d(i)>K/\delta$, so by the ratio above the
degree $N$ weighted error is at most

$$
\frac{K}{1+d(i)+\|w\|} < \delta.
$$

Taking the supremum over all points bounds the seminorm of the error by
$\delta<\varepsilon$.

`Data.tendsto_project` transfers this convergence to `P.Space`: a family
lies in some stage, and the stage inclusion is continuous
(`Data.continuous_incl`). By `Data.sum_project_singleton` the finite
partial sums of the singleton projections are these truncations, so
`Data.hasSum_project` gives the unconditional sum
`HasSum (fun i => P.project {i} f) f`.

## Closed submodules

`Data.supported_le_closed` takes a closed complex submodule $T$ that
contains `P.supported {i}` for every $i\in s$, and a family $f$ supported
in $s$. Each singleton projection of $f$ lies in $T$: for $i\in s$ it lies
in `P.supported {i}`, and for $i\notin s$ it is zero. Hence every finite
truncation of $f$, being a finite sum of these, lies in $T$, and so does
their limit $f$ since $T$ is closed.
