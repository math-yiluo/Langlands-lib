# The equivariant defect over a local ring

Let \(M\) be an equivariant simultaneous normalization of the pullback of
\(Y\to A\) to \(b:\operatorname{Spec}R\to A\). Its module `space` consists of
sections of the normalization quotient. `act` transports sections by the
inverse group element on both schemes. Contravariance gives `act_mul`.

For an algebraically closed field \(K\) over \(R\), `specialize` composes
`sections_equiv` with transport by the comparison isomorphisms of the
direct and iterated fibres and their normalizations. The resulting
isomorphism sends \(1\otimes x\) to transport by a single projection square.
`fibreMap_comm` and `compare_lift` show that acting before or after this
projection gives the same square. Applying `pull_square` proves equivariance
for every normalization of the direct fibre and every lift of the action.

Suppose \(R\) is local, the group is finite of invertible order in \(R\),
and the lattice is finite free. The number `rank` is the rank over \(R\) of
the fixed submodule after tensoring `space` with the dual of the extended
lattice. For a reduced curve family over the local ring with reduced curve
family at the given geometric fibre, `finite_free` and `diagonal_rank` give
`eq_rank`. Every value in `fibreNormalizationDefects` equals this number.
The operators on the geometric side agree by definition with those in
`equivariantNormalizationDefect`, including the inverses in both actions.

When all geometric fibres satisfy the reduced curve family hypothesis,
`normalizationGeometricPoints` supplies an equivariant family over each
geometric point and identifies its map as an ordinary normalization. This
proves `defects_nonempty`. The infimum of a nonempty set of natural numbers
belongs to it, so `local_constancy` follows from `eq_rank` by writing the
map of affine schemes as the spectrum of a ring homomorphism.
