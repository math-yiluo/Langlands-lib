# Products for the fixed coroot lattices

`fixedOrbitIndex` proves [FixedOrbitIndexStatement](CorootOrbit.md). For a
`SimpleCorootMatching` write $\Omega$ for the simple orbit labels, $L$ for
those in the Levi and $b(u)>0$ for the rational scale on label $u$. Let
$R_i$ and $R_i^M$ denote the integral spans of the full and Levi coroots on
side $i$. In the [corrected order of the indices](LatticeCoefficient.md),
with pushforward $j_*$ from the first side to the second, the formulas are

$$
 [R_2^\Gamma : j_*(R_1^\Gamma)] = \prod_{u\in\Omega} b(u),\qquad
 [(R_2^M)^\Gamma : j_*((R_1^M)^\Gamma)] = \prod_{u\in L} b(u).
$$

## Taking fixed points over the integers

`fixed_span` treats an independent family $(v_i)$ permuted by the action,
with a surjective labelling $p$ whose fibres are exactly the orbits. For
any subset $U$ of labels, a vector in the integral span of the $v_i$ with
$p(i)\in U$ has an expansion $\sum_i c_i v_i$ with integer coefficients
vanishing outside $p^{-1}(U)$. If the vector is fixed, reindexing its
translate by the permutation $\sigma_\gamma$ replaces $c_i$ by
$c_{\sigma_\gamma^{-1}i}$. Uniqueness makes the coefficients constant on
each fibre. Grouping terms by $p$ therefore expresses the vector as an
integral combination of

$$
 w_u = \sum_{p(i)=u} v_i,\qquad u\in U.
$$

Conversely, every permutation preserves each fibre, so each $w_u$ is
fixed. `independent_sums` expands a relation on the sums back into a
relation on the $v_i$. Every label occurs, so all its coefficients vanish.

## Comparing the two sides

`invariant_span` uses the integral `SimpleCorootsSpan` equality and the
independence of the simple coroots from the base. The inverse transpose on
cocharacters sends each coroot to the coroot at the permuted index.
`fixed_span` thus applies before the map $y\mapsto 1\otimes y$ defining
the image of the fixed lattice in rational coordinates.

`index_on_orbits` uses the first simple set to index both families, via
`m.e` on side 2. Compatibility preserves the first simple set, and
`m.equivariant` gives the same permutations on the matched family. The
second orbit sums remain independent after extension of scalars by
`Module.Flat.linearIndependent_one_tmul`. For each label $u$, summing
`m.scale` over its fibre gives $j_*w_{1,u}=b(u)w_{2,u}$ in rational
coordinates. Thus the two groups in the relative index are the integral
spans of $w_{2,u}$ and $b(u)w_{2,u}$, in that order.
[The diagonal index formula](DiagonalIndex.md) gives the product over $U$
by comparing with a common sublattice. This allows fractional scales and
counts each orbit once regardless of its size.

Taking $U=\Omega$ uses the two full span equalities. Taking $U=L$ uses the
Levi span equalities and the two membership equivalences. In the final
example, `AOne.orbitMatching` has one label of scale $2/3$ and no Levi
labels. The singleton and empty products give $2/3$ and $1$ respectively.
