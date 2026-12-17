# The greatest pointed stratum has defect zero

`Langlands.Ngo.Hitchin.pointedTopDefect` proves `PointedTopDefectStatement`.
The result is the geometric vanishing in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemme 5.6.4 (printed p. 101), using the normalization
defect of Corollaire 4.9.4 (p. 70). The nonempty open of smooth cameral
parameters is supplied in the hypotheses.

## Finding a smooth point

Write $S_i$ for the stratum with greatest label $i$. The frontier condition
puts every point in its closure, since every label is at most $i$. Local
closedness writes $S_i$ as an open set intersected with a closed set. The
closed set contains the closure of $S_i$, so it is the whole space. This
proves in `greatest` that $S_i$ is dense and open.

With $\deg D>2g$, `pointedSmoothLocus` gives a rational point $b$ in
$S_i$ whose individual cameral curve is smooth. Let $f$ forget the lift
of the mark and take values in the generically regular open. In
`smooth_fibre`, composing $f$ with the inclusion of this open recovers the
map to the original parameter space. Functoriality of pullback therefore
identifies the parameter at $f(b)$ with the pointed parameter at $b$.
The two projections from the base curve over a rational point agree over
the ground field by the pullback equation. Now `smooth_cameralReindex_iff`
gives smoothness of the required fibre over $f(b)$.

## Comparing the two group actions

Keep the same splitting cover $P$ and lattice $L$, and replace both
abstract groups by the one-element group. By `trivial_defect` in
`PointedTrivialDefect`, Lemme 5.6.1 and the smooth-fibre criterion give
zero for this auxiliary defect at the image of every point of $S_i$.
Only the auxiliary groups enter the order condition in Lemme 5.6.1.

The comparison `defect_le_trivial` accounts for the definition of the
defect as an infimum over normalizations and lifted actions. For a
geometric fibre $Y$ over $K$ in the reduced curve case,
`Defect.defects_nonempty` provides nonemptiness for the trivial group.
Choose a normalization $\xi:Z\to Y$ and lift attaining its minimum.
The fibre is proper and Noetherian. It is reduced because its own fibre
over the unique point of $\operatorname{Spec}K$ is reduced and identifies
with $Y$. Thus `normalizationAction` lifts the original action to the
same $Z$, giving a value that bounds the original infimum from above.

Both invariant subspaces now lie in
$$
  (K\otimes_{\mathbb Z} L)^\vee \otimes_K
  H^0(Y,\xi_*\mathcal O_Z/\mathcal O_Y).
$$
The quotient has finite-dimensional sections by `finite_sections`, using
finiteness of $\xi$ and properness of $Y$. The lattice has finite rank,
so the tensor product is Noetherian over $K$. This ensures that inclusion
of the invariant subspaces gives the desired inequality of finite ranks.
Indeed, each fixed-vector equation for the trivial group reduces to the
equation for the identity in the original group, since all action maps
send the identity to the identity.

Finally `cameral_le_trivial` applies `splitCameralFamily_geometry`.
If $P$ is empty, the split family is empty and its defect is zero.
Otherwise the reduced curve comparison applies at the canonical geometric
point over each scheme point. Hence for every $y\in S_i$ the original
defect at $f(y)$ is bounded above by zero, including when $y$ is nonclosed.
