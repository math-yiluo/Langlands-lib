# The component character on a full even orthogonal parabolic

`evenParabolicSign` proves `EvenParabolicSignStatement`. Pull back the
index-two character of `Even.FullSystem.index` along the given group
isomorphism $e$. Since $e$ identifies `G.identity` with the special
orthogonal subgroup, this character has value $1$ on `G.identity` and
$-1$ elsewhere. Every character with these values has open kernel because
its kernel contains the open subgroup `G.identity`. This uses no continuity
assumption on $e$.

For a parabolic element $t$, write $h$ for the second coordinate of
`P.project t`. It suffices to show that $t$ belongs to `G.identity` if and
only if $h$ belongs to `H.identity`.

* **Essential wing.** If the flag has a wing and the last cut differs from
  $m$, `Even.fullP_le_special_full` puts the whole matrix parabolic in the
  special orthogonal subgroup. Also $h=1$ because `H.X` is a subsingleton.
  Both membership conditions hold.
* **Stable flag.** If there is no wing or the last cut equals $m$, let
  $L=\alpha(a,i(h))$ be the matrix Levi projection of $e(t)$ supplied by
  the hypothesis. The element $L^{-1}e(t)$ lies in the unipotent radical by
  `projection_inv_mul_mem`, hence in the special orthogonal subgroup by
  `Even.fullN_le_special`. Subgroup cancellation shows that $e(t)$ belongs
  to this subgroup exactly when $L$ does.

For the stable case, `fullBlock_component` proves that the special subgroup
test on $L$ depends only on $i(h)$. Write $i(h)$ in `Even.FullLevi.chart`
coordinates. At each pair of coordinate indices, `IsFullBlockLeviProduct`
and the `entry` field of `Even.FullLevi.stableProduct` give the same entry
of `blockAction` on a basis vector. Surjectivity of `Comparison.coordEquiv`
exhausts all rows and columns, so the two Levi maps agree pointwise.
The `component` field of the stable product now tests membership of $i(h)$
in the smaller special orthogonal group, which by hypothesis is equivalent
to $h$ belonging to `H.identity`. This includes the residual binary plane
when the last cut is $m$.

Substituting the membership equivalence into the prescribed values of the
character gives the residual sign formula for every $t$.
