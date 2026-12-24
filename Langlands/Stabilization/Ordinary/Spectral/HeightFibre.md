# Compact height factors in split coordinates

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
pp. 55–56 and 59, integrates the compact factors away from one
finite place over a height fibre. Here the continuous coordinates have
already been split into the total height $x\in E$ and the kernel
coordinate $z\in K$. The kernel measure $\mu$ is locally finite.

For smooth compactly supported $f$ on $E\times K$, `compact_marginal`
shows that $h(x)=\int f(x,z)\,d\mu(z)$ is smooth with compact support.
Apply the parameter-dependent convolution theorem to the constant
function one and $z\mapsto f(x,-z)$, evaluating the convolution at
zero. The negative of the second projection of the topological support
gives a common compact support for all parameters. The first projection
contains the support of $h$.

`HeightFibre` includes discrete coordinates $j$ with total heights
$p(j)$ and finitely supported weights $c(j)$. Its `profile` is
$$
  x\longmapsto\sum_j c(j)h(x-p(j)).
$$
`regular` reduces this to a finite sum and uses translation invariance
of smoothness and compact support. Thus `schwartz` gives a Schwartz
function. `exceptional` then applies `Rapid.smooth` to obtain a Schwartz
function after a further lattice sum with rapidly decreasing coefficients
and a continuous linear height map.

The splitting, factors and measure are input data. Application to local
representations requires identifying those data and proving the rapid
decrease at the distinguished place.
