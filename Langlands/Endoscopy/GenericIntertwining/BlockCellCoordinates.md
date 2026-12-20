# Inversion coordinates on the reversed upper radical

This module identifies the domain of the Jacquet cell `jacquetCell F B μ`
of a block shape `B` of $\mathrm{GL}_N$ over a $p$-adic field with an
affine space of coordinates indexed by the inversion roots of a
permutation. It is the measure-theoretic input for writing Jacquet
integrals in stages, as in the reduction to a merged pair of adjacent
blocks in AGIKMS v3, §§2.1–2.3.

Let $w$ be the long permutation of `B`, written
`B.reversePermutation.symm`. An inversion root of $w$ is a pair
$(a,b)$ with $a<b$ and $w^{-1}(a)>w^{-1}(b)$ (`IsInversionRoot`).

- `isInversionRoot_reverse_index_iff`: a position in the block $(i,j)$ of
  the reversed shape `B.reverse` is an inversion root of $w$ exactly when
  $i<j$.
- `reverse_unipotentSubgroup_eq`: the upper radical of `B.reverse` equals
  `inversionUnipotent F.Carrier w`, the group $U\cap wU^-w^{-1}$ of upper
  unipotent matrices whose off-diagonal entries vanish outside the
  inversion roots of $w$.
- `reverseCoordinates B` is the resulting homeomorphism from that radical
  to `InversionRoot w → F.Carrier`, reading off the entries at the
  inversion roots (`reverseCoordinates_apply`). Its inverse is the inverse
  of `inversionCoordinates w` (`reverseCoordinates_symm_val`).
- `reverseRootEquiv` and `reverseBlockCoordinates` group the inversion
  roots into the rectangular blocks of `B.reverse`. Since
  `radicalMatrix_reverseBlockCoordinates` shows that the grouped
  coordinates give the same matrix, and the regrouping is a measurable
  equivalence of index sets, `measurePreserving_reverseBlockCoordinates`
  shows that it carries the product measure $\mu^{\otimes}$ on
  `InversionRoot w → F.Carrier` to the product measure on the block
  coordinates.
- `reverse_conjugatedRadicalMeasure_eq` and `jacquetCell_measure_eq`: the
  measure of the Jacquet cell, defined from the block entry measure of
  the radical, is the image of the product measure $\mu^{\otimes}$ under
  the inverse coordinate map.
- Consequently `measurePreserving_reverseCoordinates` and
  `measurePreserving_reverseCoordinates_symm` hold for any additive Haar
  measure $\mu$, and `sFinite_jacquetCell` shows that the cell measure is
  s-finite, as the image of a finite product of Haar measures.
- `reversePoint B hw μ X` is the point of the cell with coordinates $X$
  at the inversion roots of a permutation $w'$ given with a proof
  `hw : B.reversePermutation.symm = w'`; this lets a chart be written in
  the coordinates of a factorized permutation. `reversePoint_val`,
  `measurePreserving_reversePoint` and `continuous_reversePoint` record
  its matrix, its preservation of measure and its continuity.

The coordinate description of $U\cap wU^-w^{-1}$ and of its Haar measure
as a product of additive Haar measures on the root entries is standard;
the Lean proofs use `inversionUnipotent`, `inversionCoordinates` and the
block entry measure of `Langlands.Group.GL.BlockRadicalEntryMeasure`.
