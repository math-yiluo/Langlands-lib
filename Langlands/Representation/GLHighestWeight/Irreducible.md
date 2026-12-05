# Irreducibility of the polynomial highest weight action

For every field \(L\) of characteristic zero, `toPoly` sends a coordinate
vector to the corresponding linear combination of the basis polynomials.
It is injective with image `lieSpan L e`. It intertwines `hwLie` with `der`,
so irreducibility of the Lie span gives `hwLie_irreducible`.

For `hwEval_irreducible`, a subspace invariant under the matrices `hwEval`
at invertible families is invariant along each curve \(1+sE^{(i)}_{ab}\)
for \(s\ne-1\). To see that the linear coefficient also preserves the
subspace, apply a linear functional vanishing on the subspace to the
polynomial orbit of a vector in it. The resulting polynomial vanishes at
infinitely many parameters and hence vanishes identically. Linear
functionals on the quotient separate its vectors. Evaluation at the
dual-number parameter \(\varepsilon\) identifies the linear coefficient
with `hwLie` at the elementary matrix. Every matrix family is a linear
combination of elementary matrices, so Lie irreducibility now yields
group irreducibility.
