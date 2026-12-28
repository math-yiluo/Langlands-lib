# Rows from successive powers of the elliptic frequencies

Use the opposite-axis pairing and the grading of `EllipticFiltration`. Write $a$ for `EllipticCorner.seed`, $\lambda$ for `EllipticAxes.frequency` and $r_i$ for the grade of axis $i$. The range $-m\le r_i\le m$ makes $e_i=m+r_i$ a natural number. Put
$$
d_r=\begin{cases}(-1)^{-r}&r<0,\\ 1/2&r\ge 0.\end{cases}
$$
The cyclic part of row $i$ has entries $d_{r_i} a_j \lambda_j^{e_i}$. The scales allow for the sign change and the two middle axes in the lowering matrix of `EllipticTriple`.

Both middle rows have the same cyclic part. To distinguish them, `momentMatrix` adds a vector to the left middle row and subtracts it from the right. The vector `extra` is supported on the last plane and has coordinates $(1/2,-1/2)$ for even $m$ and $(\mathrm i/2,\mathrm i/2)$ for odd $m$. This choice has square $-1/2$ in the opposite-axis pairing and pairs to zero with every cyclic row, even the one of exponent zero. Let $b_i$ denote `middle i`, respectively $1,-1$ on these two rows and zero elsewhere.

`momentMatrix_columns` proves `Columns (alternating m)` for this matrix $Q$. Conjugation interchanges the two frequencies on each plane. The real involution on the row index preserves grade and interchanges the two middle rows exactly when $m$ is even. The proof checks the extra direction separately for the two parities.

For strictly decreasing positive $k$ and any natural number $n$ such that $r_i+r_j+n\le 0$, `momentMatrix_pair` proves
$$
\sum_a Q_{ia}\lambda_a^n Q_{j,a^{\mathrm{swap}}}=
 d_{r_i}d_{r_j}(-1)^{e_j}\,2(-1)^m\,\mathbf1_{r_i+r_j+n=0}
 -0^n b_i b_j/2.
$$
Here $0^0=1$. The cyclic part reduces to `seed_moment` at exponent $e_i+n+e_j$ since swapping axes negates the frequency. For the correction, group the two terms on each plane. Only the zero plane contributes, and there the two cross terms cancel by the parity choice. This constructs rows with prescribed leading pairings. It makes no assertion of exact orthogonality in positive total grade.
