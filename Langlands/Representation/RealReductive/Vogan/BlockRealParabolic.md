# Matrix normalizers for conjugate block parabolics

This module describes the paired-basis matrix calculation for the real parabolic normalizers in Mœglin–Waldspurger I.7, printed pp. 626–627. The integer grading orders the diagonal blocks. Exchange of the paired basis indices reverses the grading. Conjugation of the real form acts by entrywise conjugation and that exchange, while the Cartan involution is the negative transpose with the same exchange.

`blockReversalCartan_preserves_blockTriangular` gives stability of the upper block algebra in these coordinates. `blockRealParabolicNormalizer` identifies its normalizing real matrices with the real block diagonal matrices. The latter preserve the block conditions under conjugation by multiplication of block triangular matrices.

For the forward implication the proof first works over \(\mathbb C\). If a normalizing matrix has a nonzero entry below a block boundary, conjugating matrix units forces corresponding entries of its inverse to vanish. A nonzero determinant term of the inverse gives an injection from the larger set of column indices to the smaller set of permissible row indices. This is impossible by cardinality. The matrix is therefore block upper triangular, and invariance under the real structure forces the opposite entries to vanish as well.
