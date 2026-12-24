# The reciprocal height covolume in the norm-one mass

`tamagawaMeasure` proves [`TamagawaMeasureStatement`](TamagawaMeasure.md).
Fix an `AdelicVolume` $m$ with full Haar measure $dg_0$, norm-one measure $ds_0$
and continuous section $s$. Write $dv$ for Lebesgue measure in the dual
coordinates of its integral character basis. If $dg=a\,dg_0$ and $dx=b\,dv$,
then the measure required on the norm-one group is $(a/b)\,ds_0$.
The proof gives the same scaling on the rational quotient.

1. In the dual coordinates use `ZSpan.isAddFundamentalDomain` for the
   coordinate basis. Its fundamental domain is the product of the
   half-open intervals $[0,1)$. Uniqueness of additive Haar measure writes
   $dx=b\,dv$ with $b>0$. By `Real.volume_pi_Ico` the box has Lebesgue
   measure one, even for the empty product at rank zero. This proves
   `TamagawaMeasure.covolume_eq` and `covolume_pos`.
2. `splits_iff` uses the map $J(v,h)=s(v)h$. Each evaluation of the
   character logarithm of $J(v,h)$ at a basis character gives the
   corresponding coordinate of $v$, since $h$ is norm-one and the lift
   has the prescribed logarithm. Hence $J$ is injective by cancellation.
   Since $J$ is continuous and injective with Polish domain and Hausdorff
   target, it is a measurable embedding.
   The product with second measure $(a/b)\,ds_0$ pushes to $a\,dg_0$
   by the defining product identity of `AdelicVolume`. Any other s-finite
   solution has the same product measure by injectivity of pushforward.
   Evaluate on the product of the closed unit ball with each measurable
   set in the norm-one group and cancel the finite, positive mass of the ball.
3. `quotient_smul` unfolds the discrete quotient measure into restriction
   to a fundamental domain and pushforward to the left cosets. Each
   operation commutes with scalar multiplication. Haar uniqueness on
   the adelic group supplies $a$ for any given full Haar measure. Taking
   real mass of the quotient gives $(a/b)$ times `m.covolume`. This
   uses `Measure.real`, which sends infinite mass to zero, so the
   calculation requires no finiteness assumption on the quotient.
4. With $a=1$, `mass` gives the reciprocal height covolume times the
   original real mass. Substitute the arithmetic equalities in
   `KottwitzVolume` and `OnoVolume`. In `recover`, multiplying by the
   positive height covolume recovers the absolute factor, cast to complex
   scalars. Applying `recover` to the group and to its descendant under
   their respective `KottwitzVolume` hypotheses gives the formula
   \[
     \texttt{stableWeight}=\texttt{stableIndicator}\,(b_G u_G)(b_D u_D)^{-1},
   \]
   where $u_G,u_D$ are the quotient masses at the chosen height
   covolumes $b_G,b_D$. The arithmetic mass identities enter as hypotheses.
