# Truncation and admissibility of affine jets

`Langlands.AffineJet.truncation` proves `TruncationStatement` from
[`Langlands.Algebra.AffineJet`](../AffineJet.md) for any commutative ring
$k$, coordinate type $J$ and natural numbers $M,N$, including level zero.

For each coordinate $j$ and $i < N$, `PowerSeries.coeff_mk` reads the
coefficient of degree $i$ of `lift z` as the prescribed value $z(j,i)$.
This proves `truncate_lift`. For two arcs $x,y$, `PowerSeries.X_pow_dvd_iff`
identifies divisibility of $x(j)-y(j)$ by $X^N$ with the vanishing of its
coefficients below $N$. Each such coefficient is the difference of the
corresponding coefficients of the two arcs. Taking all $j$ gives both
directions of `truncate_eq_iff`.

Suppose $M \le N$. The inclusion of `Fin M` in `Fin N` preserves the
numerical index. Thus `project_truncate` holds by definition.
If $S$ is admissible at level $M$, `Admissible.image_eq_preimage` gives
\[
  \operatorname{truncate}_N(S) =
  \operatorname{project}^{-1}(\operatorname{truncate}_M(S)).
\]
For the forward inclusion the same arc witnesses membership in the shorter
image. Conversely, if the projection of $z$ belongs to the shorter image,
then the $M$-jet of `lift z` belongs to that image, since it equals the
projection of $z$. Admissibility puts `lift z` in $S$, and its $N$-jet is $z$.

Finally, `Admissible.mono` pulls the image equality back along `truncate N`.
The right side then reduces to the inverse image of the shorter image under
`truncate M`, which is $S$ by the given admissibility.
