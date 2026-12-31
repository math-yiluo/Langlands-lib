# Counting orthogonal subfamilies under restriction

`HasOrthogonalSubfamily` requires equivariant isometric embeddings of an
indexed family of irreducibles with mutually orthogonal images. They need
not exhaust the ambient representation. An orthogonal sum embedded by an
isometric intertwiner gives such a family by composition.

Let $\pi$ be a unitary representation of $G$ with an orthogonal decomposition
into $m$ irreducibles, and let $H$ have finite index. For any finite orthogonal
subfamily of $\pi|_H$ indexed by $I$,
`IsOrthogonalSumOf.card_subfamily_le_mul_index` proves
$$
 |I| \le m [G:H].
$$
Repeated types count separately. The embeddings into the restricted
representation are the only data needed on the subgroup side.

## Proof

This extends the argument of `OrthogonalSumIndexCount` to partial families.
For the embeddings $a_s$ and a vector $x$, let $z=\sum_s a_s a_s^* x$.
Orthogonality gives $\langle x,z\rangle=\langle z,z\rangle$ and
$\|z\|^2=\sum_s\|a_s^*x\|^2$. Expanding $\|x-z\|^2$ proves the Bessel
inequality `sum_norm_sq_adjoint_coordinates_le`.

Write $b_t$ for the full summand embeddings. The coset sum of the squared
norms of the $a_s^*$ coordinates of translates of $b_t y$ is
$c_{st}\|y\|^2$ by `exists_cosetProjectionNormSq_scalar`. The Bessel
inequality on each translate bounds each column sum by the index.
For a fixed $s$, expand $x=a_s y$ with $y\ne 0$ in the full sum. Bound
the norm of each projected term by the square root of the corresponding
coset sum and apply Cauchy–Schwarz. The full sum preserves the sum of
squared coordinate norms, giving $\|y\|^2\le (\sum_t c_{st})\|y\|^2$.
Thus each row sum is at least one. Summing both ways gives the bound.
