# Finite sums over level orbits

For a Weil fibration with projection $q:G\to D$ and subgroup $T$, the set
`fibreLevelPiece q T K g` is the image of $gK$ in $q(T)\backslash D$.
This describes the scalar pieces used for the similitude products in
Kottwitz (1986), §4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285.
The measure statements here are derived from the quotient formulas in
`WeilFibreLevel` and `WeilFibreKernel`.

* `measure_fibreLevelPiece` assumes $q(K)$ open and both $q(K)$ and its
  intersection with $q(T)$ of mass one for their respective Haar measures.
  Commutativity of $D$ identifies the piece with a right translate of the
  orbit of the identity. The quotient formula for open subgroups and right
  invariance then give mass one.
* `integrable_fibre` starts with an integrable measurable complex test
  invariant under the open level $K$, with the kernel Haar normalized on
  the level intersection. The fibre integral of its norm is constant on
  each level orbit by transport of the fibre measures. On a measurable
  orbit of mass one this value is bounded by the ambient absolute integral,
  giving integrability at the specified lift.
* `integral_eq_sum` assumes finitely many pairwise disjoint measurable
  orbits of mass one covering the projection of all nonzero test values.
  The complex fibre integral vanishes off their union and is constant on
  each orbit. Splitting the base integral therefore gives the sum of the
  representative fibre integrals, including the empty sum case.
