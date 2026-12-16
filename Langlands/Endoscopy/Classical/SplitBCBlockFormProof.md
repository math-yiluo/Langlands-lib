# Hyperbolic pairs in block order

`Langlands.Endoscopy.SplitBC.blockForm` proves
[`BlockFormStatement`](SplitBCStatement.md#form-conventions) over every
characteristic-zero field and for every rank $n$, including zero. The
comparison follows by reordering the coordinates of the [two Gram
matrices](SplitBC.md#matrix-groups-and-flags) from AGIKMS, Appendix A.3,
pp. 140–141 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## The two blocks of indices

In dimension $d$, write $\bar i=d-1-i$ with indices starting at zero.
`blockIndex` sends the left copy of `Fin n` to $i$ and the right copy to
$\bar i$. Each map is injective. The first image lies below $n$ and the
second starts at $d-n\ge n$, so `blockIndex_injective` follows by separating
the two copies. For $d=2n$ the source and target have equal cardinality,
which gives `blockIndex_sp_bijective`. For $d=2n+1$ the selected coordinates
omit the middle index $n$.

## Gram matrices

The proof computes the entries in all four blocks. Only a column paired
with its row by reversal can contribute. Such entries lie in opposite
blocks and have equal indices within their respective copies of `Fin n`.
In the alternating form the sign is positive for a left row and negative
for a right row. In the symmetric form both signs are positive. Thus
`gram_sp_block` and `gram_oddSO_block` give, respectively,

$$
\begin{pmatrix}0&I\\-I&0\end{pmatrix}=-\texttt{Matrix.J},
\qquad
\begin{pmatrix}0&I\\I&0\end{pmatrix}=\texttt{OrthogonalMatrix.polarMatrix}.
$$

The second equality identifies the restriction of the odd form with the
[polar form](../../GroupScheme/OrthogonalMatrix/Basic.md) of the even
hyperbolic quadratic space. It makes no group identification for odd SO.

## Symplectic points

For the symplectic family the determinant condition in `points` drops out.
With the identity involution, membership reduces to $A^t Q A=Q$ for the
underlying matrix $A$ of the given invertible element. Let $S$ reindex rows
and columns by the symplectic `blockIndex`. Bijectivity makes $S$ injective
on matrices (`Matrix.submatrix_injective`) and allows the summation index
in each product to be reordered (`Matrix.submatrix_mul`). Transposition
commutes with this simultaneous reindexing. Writing $B=S(A)$ and
$J=\texttt{Matrix.J}$, we therefore obtain

$$
 A^t Q A=Q \quad\Longleftrightarrow\quad B^t(-J)B=-J
 \quad\Longleftrightarrow\quad B^t J B=J.
$$

The last step cancels the global minus sign. Mathlib's
`SymplecticGroup.mem_iff'` gives precisely this column-vector criterion
for membership of $B$ in `Matrix.symplecticGroup`.
