# The simple root in rank one for Sp₂ and SO₃

`Langlands.Endoscopy.SplitBC.rankOne` proves
[`RankOneStatement`](SplitBCStatement.md#rank-one) over every field $F$ of
characteristic zero. Let $t\in F^\times$ and $x\in F$. We number matrix
positions from one, so the unique simple root has Lean index `0 : Fin 1`.

The proof evaluates `gram` on every pair of indices in `Fin 2` or `Fin 3`.
The column must be the reverse of the row for the entry to be nonzero.
Only the second row of the symplectic form contributes a minus sign. This gives

$$
Q_{\mathrm{Sp}_2}=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
Q_{\mathrm{SO}_3}=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix}.
$$

The index is final, so `simpleRoot` reduces to $t^2$ for $\mathrm{Sp}_2$
and $t$ for $\mathrm{SO}_3$. For the root matrices the proof expands
`rootMatrix` and `rootVector` entrywise, simplifies the matrix units and
enumerates the row and column indices again.

* For $\mathrm{Sp}_2$ the definition omits the reflected unit, which would
  coincide with $E_{12}$. The result is $I+xE_{12}$.
* For $\mathrm{SO}_3$ reversal fixes the middle position and sends the first
  to the third. The vector is $E_{12}-E_{23}$, so the reflected entry is
  $-x$. The quadratic correction in `rootMatrix` subtracts $(x^2/2)E_{13}$.

Thus the two matrices are respectively

$$
\begin{pmatrix}1&x\\0&1\end{pmatrix},\qquad
\begin{pmatrix}1&x&-x^2/2\\0&1&-x\\0&0&1\end{pmatrix}.
$$

The forms, characters and root vectors specialize AGIKMS, Appendix A.3,
pp. 140–141 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The quadratic term in the [matrix model](SplitBC.md#pinning-and-character)
comes from the square $(E_{12}-E_{23})^2=-E_{13}$ in the truncated
exponential. Lean evaluates the resulting polynomial directly.
