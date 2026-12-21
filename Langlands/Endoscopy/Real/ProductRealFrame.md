# Cartan coordinates and the half sum in types C and D

Let $m=\lfloor N_O/2\rfloor$ and $d=N_O\bmod 2$. `Cartan.Frame` gives
continuous coordinate characters on a Cartan subgroup with logarithmic
differentials $e_j$ for $0\le j<m$. It also gives a bijection with the
specified positive roots $P$. The required values of the roots are the
additive forms corresponding to the factors of `Cartan.roots` in
`ProductRealCartan`.

For a fixed $j$, `RootAt j` indexes the pairs $e_j+e_i,e_j-e_i$ with
$i<j$, together with $d$ copies of $2e_j$ (one in type C and none in
type D). `sum_rootValue` first sums over the two signs. Each pair gives
$2e_j$, so the total is $2(j+d)e_j$. `Frame.rho` reindexes the defining
sum of `rhoFunctional` by the bijection and halves the result, giving
$$
  \rho(X)=\sum_{j=0}^{m-1}(j+d)e_j(X).
$$
This allows empty lists of roots and empty rows.

`Frame.parameter` is the sum of the signed plane coordinates weighted by
the natural half-weights, with an injection assigning a coordinate to each
orthogonal plane. `Frame.hasWeights` assumes this is the differential of
the given genuine parameter. For central test points in the Cartan identity
component, `exists_cartanZeroExp_of_mem_connectedComponent` supplies a
logarithm. When all coordinate characters restrict to the same scalar on
the test group, the exponential identities and the computed half sum give
`EllipticSeed.HasWeights`. The group-specific coordinates, the bijection
with the positive system, and the parameter identification are inputs.
