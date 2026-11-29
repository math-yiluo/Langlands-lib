# Separating block scalars for equal-block segment tensors

This module works over an arbitrary nonarchimedean local field
`F : LocalFieldPackage` with topological datum `T`. It contains the
combinatorics of the uniform block shape with \(m\) blocks of size \(r\)
and a central element of its Levi subgroup that separates the reorderings
of a segment tensor. These are the all-field counterparts of the
declarations of the same names in the namespace `Langlands.SegmentFullJacquet`
of `Langlands/Representation/Classification/SegmentFullJacquetCentral.lean`
and `SegmentFullJacquetSplitting.lean`, which are stated over p-adic fields.
The field-independent inputs, such as `perm_eq_of_weightedSum_eq`, are
imported from those modules rather than restated.

## Scalars

- `separatingEntries T m` is the family of units \(j \mapsto \varpi^{m^j}\),
  where \(\varpi\) is the uniformizer unit of `T`.
- `uniformizerAbs T` is the normalized absolute value \(|\varpi| = q^{-1}\)
  as a real number. `uniformizerAbs_pos` and `uniformizerAbs_lt_one` show
  \(0 < |\varpi| < 1\); the second uses that the residue field has more than
  one element.
- `segmentScalar T ω r m g` is the product over the blocks \(i\) of the
  character \(\omega \cdot \nu^{i}\), restricted to scalar matrices of size
  \(r\), evaluated at \(\varpi^{m^{g(i)}}\). Here \(\omega\) is a character of
  \(F^\times\) and \(\nu^{i} = |\det|^{i}\), so that
  \(\nu^{i}(a I_r) = |a|^{ri}\).
- `segmentScalar_eq` computes, for a permutation \(g\),
  \[
  \texttt{segmentScalar}(g) = \Bigl(\prod_j \omega(\varpi^{m^j})\Bigr)\,
  |\varpi|^{\,r \sum_i i\, m^{g(i)}} .
  \]
  The first factor does not depend on \(g\) because \(g\) only permutes the
  arguments of \(\omega\).
- `segmentScalar_injective` shows that distinct permutations have distinct
  segment scalars when \(r > 0\). The first factor is nonzero, powers of
  \(|\varpi|\) are strictly decreasing, and `perm_eq_of_weightedSum_eq`
  recovers \(g\) from \(\sum_i i\, m^{g(i)}\) by uniqueness of base-\(m\)
  digits.

## Block permutations

- `blockPerm F w` is the permutation of the \(m\) blocks induced by a minimal
  permutation `w` conjugating the uniform Levi onto itself (its block map,
  bijective by `TotalConjugatingCount.blockMap_bijective`);
  `blockPerm_apply` unfolds it.
- `blockPerm_injective` and `blockPerm_surjective` show that every block
  permutation arises from exactly one such minimal permutation; surjectivity
  uses the canonical block reordering `BlockShape.blockPermutation`.
  `blockPermEquiv` packages the bijection, with the simplification lemmas
  `blockPermEquiv_apply` and `blockPerm_blockPermEquiv_symm`.
- `isMinimalRepresentative_adjacentMerge_iff` states that such a minimal
  permutation is also a minimal representative for the shape merging blocks
  \(k\) and \(k+1\) exactly when its block permutation keeps their order.

## The separating element

- `separatingScalar F T m r hr` is the block scalar
  \(\operatorname{diag}(\varpi^{m^0} I_r, \ldots, \varpi^{m^{m-1}} I_r)\) of the
  uniform Levi, and `separatingScalar_comm` shows that it is central there.
- `nonempty_transport_equiv_permuted` states that the Weyl transport of an
  external tensor of a family of representations of the blocks, along a minimal
  self-conjugating permutation `w`, is equivalent to the external tensor of the
  family reordered by the inverse of `blockPerm F w`. It identifies `w` with
  the canonical block reordering and applies `blockPermutationTensorEquiv`.

The transport and tensor conventions are those of Bernstein and Zelevinsky
(1977), §§1.6–1.7 and 2.12, and the determinant twists are those of the
segments of Zelevinsky (1980), §3.1, printed pp. 180–181. The separating
element is an internal device: it gives the simple factors of the equal-block
geometric filtration of a segment product pairwise distinct scalar labels.
