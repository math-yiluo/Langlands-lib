# Orienting a discriminant root by a chart

Let $E$ be a complex chart over a real chart of discriminant $d$. Define `EllipticFrame.orientedRoot E` to be the square root $r$ of $d$ for which the matrix `frame r E` in the split coordinates has determinant one. This choice fixes the chart throughout. It satisfies $\overline r=-r$ for even $m$ and $\overline r=r$ for odd $m$.

To see existence, start with `EllipticFrame.squareRoot` applied to `realEllipticSignature`. Its frame is an isometry, so its determinant squares to one by the argument of `RealEllipticFrameProof`. By the formulas in `EllipticFrame.change`, replacing $r$ by $-r$ interchanges the two output axes indexed by the zero plane and leaves the others untouched. This reverses the determinant and preserves the conjugation rule. The same calculation gives uniqueness in `eq_orientedRoot_iff`, since any two square roots agree up to sign.

Let $F$ be another chart for $d$, possibly with different signs. In the coordinates of $E$, the transition from $E$ to $F$ satisfies

$$
  \operatorname{frame}(r,E)\,\operatorname{inChart}(E,E.\mathrm{transition}(F))
   = \operatorname{frame}(r,F).
$$

Indeed the two sides agree on each column by `EllipticTransport.frame_apply` and the defining action of the transition. Taking determinants at the root selected by $E$ gives `orientedRoot_eq_iff` by `inChart_det` and `realEllipticStable.stable_iff`. The two roots agree precisely when $E$ and $F$ are stably related as charts.

In particular, for $m>0$, any `EllipticClifford.CommonFrame` at $F$ built with the root selected by $E$ gives `E.Stable F`. Its frame is the vector image of a spin element and hence has determinant one. This implication uses only the frame equality in the based data and `EllipticClifford.special`.
