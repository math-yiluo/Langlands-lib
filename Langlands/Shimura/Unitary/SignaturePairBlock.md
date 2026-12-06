# Two-index blocks in signature matrix algebras

This module isolates a \(2\times 2\) block inside \(n\times n\) complex
matrices. It is elementary linear algebra used to describe centralizers of
diagonal matrices with exactly one pair of equal entries.

## Definitions

Fix two distinct indices \(i\ne j\) in `Fin n`.

- `pairSplit i j h` identifies `Fin 2 ⊕ {k // ¬(k = i ∨ k = j)}` with
  `Fin n`. It sends `Sum.inl 0` to \(i\), `Sum.inl 1` to \(j\) and every
  other index to itself.
- `pairBlock i j h B u` is the \(n\times n\) matrix with the \(2\times 2\)
  block \(B\) on the rows and columns \(i, j\), in this order. Its other
  diagonal entries are \(u_k\) and its other entries are zero. In Lean it is
  the reindexing of `fromBlocks B 0 0 (diagonal u)` along `pairSplit`.
- `pairBlockPart i j h X` is the \(2\times 2\) submatrix of \(X\) on the rows
  and columns \(i, j\).
- `pairSignature i j r` counts how many of \(i, j\) lie among the first
  \(r\) indices.

## Results

- `pairBlock_mul`, `pairBlock_one`, `pairBlock_add` and `pairBlock_smul`:
  `pairBlock` is compatible with products, the identity, sums and scalars,
  blockwise in \(B\) and entrywise in \(u\).
- `pairBlockPart_pairBlock`: the block part of `pairBlock i j h B u` is
  \(B\). `pairBlockPart_one`: the block part of the identity is the identity.
- `pairBlock_apply_of_not_mem`: at an index \(k\notin\{i,j\}\) the diagonal
  entry of `pairBlock i j h B u` is \(u_k\).
- `eq_of_submatrix_pairSplit`: two matrices agree once their reindexings
  along `pairSplit` agree.
- `diagonal_eq_pairBlock`: \(\operatorname{diag}(d)\) is the pair block
  with block \(\operatorname{diag}(d_i,d_j)\) and diagonal \(d\).
- `eq_pairBlock_of_commute`: let \(X\) commute with
  \(\operatorname{diag}(a)\). Suppose \(a_k = a_l\) with \(k\ne l\) only for
  \(k, l\in\{i,j\}\). Then \(X\) equals the pair block of its own block part
  and its own diagonal entries. The proof compares the \((k,l)\) entries of
  \(X\operatorname{diag}(a)\) and \(\operatorname{diag}(a)X\): they give
  \(X_{kl}(a_l-a_k)=0\).
- `eq_diagonal_of_commute`: if \(a\) is injective, every matrix commuting
  with \(\operatorname{diag}(a)\) is diagonal.

## The signature form

`signatureMatrix n r` is the diagonal matrix with \(r\) entries \(1\)
followed by \(n-r\) entries \(-1\). `signatureAdjoint n r` is the adjoint
\(X\mapsto J X^{*} J\) for this matrix \(J\). Let \(i<j\). Then
`signatureMatrix_eq_pairBlock` writes \(J\) as the pair block with block
`signatureMatrix 2 (pairSignature i j r)`. The ordering \(i<j\) is used here:
when exactly one of the two indices lies among the first \(r\), that index is
\(i\). `signatureAdjoint_pairBlock` gives the adjoint of
`pairBlock i j h B u`. It is the pair block with block
`signatureAdjoint 2 (pairSignature i j r) B` and diagonal \(\bar u\).
Together with `pairBlock_mul`, this computes the product of a pair block
with its adjoint block by block.
