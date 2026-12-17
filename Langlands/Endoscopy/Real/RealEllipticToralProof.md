# The special orthogonal centralizer of the grading

`Langlands.Endoscopy.Real.realEllipticToral` proves
[`RealEllipticToralStatement`](RealEllipticToralStatement.md). In the paired
isotropic basis, a complex isometry of determinant one whose nonzero entries
join axes of equal grade is diagonal with a unit on every axis. This supplies
the grade-preserving step of `EllipticToral.centralizer` by direct linear
algebra, independently of the torus normalizer statement.

## The middle plane

Write $i^*$ for `i.swap`, the axis paired with $i$. The axes $l$ and $r$
indexed by `inl none` and `inr none` form the grade-zero pair. For the
ordinary axes in the first half, `EllipticPosition.grade_eq` recovers the
axis from its positive grade. Applying `EllipticFiltration.grade_swap`
reduces negative grades to the same calculation. At zero,
`EllipticFiltration.middle_pair` gives just $l$ and $r$. Thus `same_grade`
leaves only $(l,r)$ and $(r,l)$ as possible off-diagonal positions.

Write the middle block in the order $l,r$ as
$\begin{pmatrix}a&b\\c&d\end{pmatrix}$. Whenever the first column in the
pairing $\sum_k Q_{ki}Q_{k^*j}$ has grade zero, `middle_pairing` reduces the
sum to the terms $k=l,r$. The two self-pairings and the mutual pairing give

$$
2ac=0,\qquad 2bd=0,\qquad ad+cb=1.
$$

Dividing by two over $\mathbb C$ gives $ac=bd=0$. If $c=0$, then $ad=1$,
so $d\ne 0$ forces $b=0$. The whole matrix is diagonal. In `diagonal_units`,
the pairing of columns $i$ and $i^*$ equals one, so some entry in column
$i$ is nonzero. Diagonal support forces this entry to be $Q_{ii}$. The
resulting units witness `Monomial 1 Q`.

## Excluding the exchange

If $a=0$, then $cb=1$, so $b\ne 0$ forces $d=0$. Every nonzero entry now
satisfies $i=\sigma(j)$ for the transposition $\sigma=(l\ r)$. In
`no_exchange`, permuting the rows by $\sigma$ gives a diagonal matrix.
It remains an isometry because $\sigma$ commutes with $k\mapsto k^*$,
so `Equiv.sum_comp` reindexes the column pairing without changing it.

By `diagonal_units` and `EllipticPosition.diagonal_form`, this new matrix
has reciprocal units on each pair of axes. In `det_diagonal_isometry`,
`Fintype.prod_sum_type` splits the diagonal product into its two halves.
Multiplying corresponding factors gives one on each pair and hence
determinant one. But `Matrix.det_permute` gives determinant
$-\det Q=-1$ for the single row exchange. This contradiction rules out
$a=0$. The argument also covers $m=0$, when the middle plane is the whole
space.
