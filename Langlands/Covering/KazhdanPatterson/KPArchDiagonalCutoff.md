# Normalizing the diagonal quotient over the complex numbers

The subgroup `complexDiagonal k` consists of all invertible diagonal matrices,
including those with nontrivial phases. It is closed by the entrywise diagonal
condition. It is commutative and is the full centralizer of a diagonal with
distinct entries, since commuting with that diagonal forces each off-diagonal
entry to vanish.

The logarithm `alpha` of the positive Iwasawa diagonal is right unitary
invariant. Left multiplication by a complex diagonal adds the vector of
logarithms of its absolute values. To see this, factor the diagonal into a
positive part and a unitary part, conjugate the upper unipotent factor and
use uniqueness of the Iwasawa coordinates. Restricted to `complexDiagonal k`,
`alpha` has compact preimages of compact sets. Indeed, each such preimage is
closed in the diagonal subgroup and its image in the group lies in a compact
product of the unitary group and positive diagonals.

For any Haar measure on the diagonal subgroup, `exists_diagonal_normalizer`
constructs a nonnegative continuous function $b$ on the logarithmic coordinate
space such that

$$\int_T b(\alpha(tg))\,dt=1$$

for every group element $g$. The Lean statement uses the nonnegative extended
real integral in `IsNormalizingFunction`. Start with a nonnegative continuous
compactly supported function nonzero at the coordinate of the identity. Its
pullback to $T$ is compactly supported and has positive integral. Divide by
this integral. Replacing $t$ by $tg$ inside the coordinate has the same effect
as translating $t$ by the positive diagonal with coordinate $\alpha(g)$, so
left invariance gives the formula. This construction prepares the comparison
of orbital integrals with unipotent integrals.
