# Diagonal invariants after field extension

`DefectExtension.defect_eq` compares the two equivariant normalization
defects over fields \(K\subseteq K'\). It assumes an isomorphism
\[
K'\otimes_K H^0(Y,\xi_*\mathcal O_Z/\mathcal O_Y)
\simeq H^0(Y',\xi'_*\mathcal O_{Z'}/\mathcal O_{Y'})
\]
that intertwines pullbacks on sections on the generators \(1\otimes m\).
The same lattice action is used over both fields. The lemma does not
require the sections to be finite dimensional or the group order to be
invertible. It compares `Module.finrank`, which takes the value zero on
infinite-dimensional spaces.

## Fixed spaces

`fixed_rank_field` works for any indexed family of linear operators
\(a_g\) on a vector space \(M\). It uses `Defect.fixed` from
`Langlands.AlgebraicGeometry.NormalizationDefect.Algebra`. Let \(F\) be
the common fixed subspace. Flatness gives an injection of
\(K'\otimes_K F\) into \(K'\otimes_K M\). The intertwining relation on
unit tensors extends to all tensors by linearity, so this injection
followed by the given isomorphism takes values in the new fixed space.

For surjectivity onto that space, transport a fixed vector back to
\(K'\otimes_K M\). Choose a \(K\)-basis \((u_i)\) of \(K'\).
`TensorProduct.equivFinsuppOfBasisLeft` writes the tensor uniquely as
\(\sum_i u_i\otimes m_i\) with finite support. Tensor induction shows
that the coefficient at \(i\) after applying the extended operator is
\(a_g(m_i)\). Hence every \(m_i\) belongs to \(F\), and the same finite
sum with coefficients in \(F\) gives a preimage. The resulting range
identification and `Module.finrank_baseChange` give the equality.

## The dual lattice and the action on sections

`diagonal_rank_field` applies this argument to `Defect.diagonal`.
As in `Defect.diagonal_rank`, scalar extension distributes over tensor
products, and the dual of the extended finite free lattice commutes with
base change by `IsBaseChange.toDualBaseChange`. Evaluating at
\(1\otimes l\) checks compatibility with the contragredient action,
which evaluates the original functional at \(1\otimes\kappa(g^{-1})l\).
Finally `defect_eq` applies the intertwining hypothesis at \(g^{-1}\)
on sections, precisely the inverse used in `normalizationDefectInvariants`.
