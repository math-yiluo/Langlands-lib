# The Lie centralizer of a maximal commutative subspace of `𝔨`

`compactCommutativeLieSubalgebra` views a maximal commutative subspace of the
realized compact Lie algebra as a subalgebra `𝔱` of `𝔤`. The Lie centralizer of
`𝔱` is stable under `†` because the elements of `𝔱` are `†`-skew. In
`lieSubalgebraCentralizer_eq_sup_compactCommutative`, the projections
`(X − X†)/2` and `(X + X†)/2` of a centralizing element therefore still commute
with `𝔱`. Maximality puts the skew projection in `𝔱`, and the symmetric projection
belongs to the centralizer in `𝔭`. The two summands are disjoint by
`isCompl_realKAlgebra_pSpace`.

When the symmetric summand vanishes,
`isCompactCartan_of_maximalCommutative_of_inf_pSpace_eq_bot` extends `𝔱` to a
Cartan subalgebra using `exists_cartan_of_abelian_of_dagger_stable`. Since that
Cartan is abelian, it lies in the centralizer of `𝔱`, which is `𝔱` itself.

The decomposition uses Wallach, *Real Reductive Groups I* (1988), §2.1.4,
printed pp. 43–44. The compact Cartan criterion is the zero-split-part case of
the fundamental Cartan construction in §2.3.4, printed pp. 57–58.
