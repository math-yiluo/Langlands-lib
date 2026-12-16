# Orbital identities on a separating family of tests

`KPGenuineOrbitFamily.vanish_of_multipliers` gives a criterion for vanishing
of a weighted sum of orbital integrals on all continuous compactly supported
anti-genuine tests. The cover projection is a quotient map, with each pair
of points in a fibre related by a coefficient translation. The pushforward
of each quotient measure by its orbit map is finite on compacts.

Take a family $T$ of such tests with a member nonzero at each point and a
point-separating real algebra $R$ of continuous functions on the base. It
suffices to have vanishing on the functions

$$
  x \longmapsto g(p(x)) f(x), \qquad f\in T,\quad g\in R.
$$

Here $p$ is the covering projection. `KPGenuineOrbitFamily.orbitalKernel` bundles the kernel of the sum on all continuous
compactly supported tests as a complex subspace closed under dominated limits.
`mem_orbitalKernel` identifies membership with vanishing of the sum.
Integrability holds by the
pushforward hypothesis, and the sum for each test has finite support by the
compact finiteness property in `KPGenuineOrbitFamily`. For a sequence
dominated by a compact test and converging pointwise to another compact test,
the union of the two compact supports gives one finite index set for the
entire sequence and its limit. Dominated convergence on each centralizer
quotient therefore gives convergence of the sum. The kernel now satisfies
the hypotheses of `kpTraceAntiGenuine.mem_of_multipliers`.

`KPTraceCoverData.powerOrbitVanishing_of_multipliers` applies this criterion
to the one-block rational power family with distinct power classes, rank
$r>1$ and Mezo's Assumption 1. The adelic projection is continuous, open and
surjective. Its kernel consists of the coefficients, which gives the fibre
condition. Assuming nonzero quotient measures as well, the conclusion is
`PowerOrbitVanishing`, the hypothesis used in rational orbital separation.
The criterion leaves the test identity on the specified products as input.
