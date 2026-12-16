# Iterating one exterior translation

Write $L_a=\Re x_a-k_a/2$, $U_a=\Re x_a+k_a/2$ and let $t_a$ denote the
real discrete parameter. Consider two centered real segment quotients from
unitary discrete blocks. The block at $i$ has rank two with induced data
$c$ and $t_i=\mathrm{weight}(c)/2$. Write $j$ for the other index.
`SingleTranslation.RealDualExteriorIteration` gives `CenteredSwap`, a
bijective intertwiner from the reversed coarse induction to the original,
under the strict inequality $U_i-L_j<1+t_i-t_j$ and either of the following
conditions constituting `ExteriorStepCondition`.

* $U_j+t_j\le U_i+t_i$.
* $k_i=0$, block $j$ has rank two with induced data of weight at least
  $\max(2,k_j)$, and $L_j+t_j\le\Re x_i+t_i$.

The argument derives this criterion from `realCenteredPairWeightedSwap`
and the two separation lemmas `realDualExteriorLeading` and
`realDualExteriorTrailing`. Choose a natural number strictly above
$U_j-L_i-(1+t_i-t_j)$. When zero suffices, both directions satisfy the
weighted bound since $t_i-t_j\le |t_i-t_j|$.

For the induction step, `stepOfRank` specializes `exists_exteriorStepEntry`
to the given rank. Raise the weight at $i$ by one and lower the center at
$j$ by $1/2$. The parameter $t_i$ increases by $1/2$, so the strict
inequality persists, either separation condition persists, and the quantity
bounded by the induction index decreases by one. Apply induction to obtain
the swap on these new blocks. The relevant separation lemma and the
central projection in the step data give descent via
`realDualExteriorCentered`.
