# Rescaling the centralizer measures in stable weighted Lie sums

`Langlands.Endoscopy.Weighted.stableMeasure` proves
[`StableMeasureStatement`](StableMeasure.md). With the ambient Haar measure
and the real measure for Arthur's weight fixed, multiplying all centralizer
measures by the same $a>0$ divides each weighted class sum and each stable
value by $a$.

## The class sum

Fix a class $c$ and let $F_c$ be the product of Arthur's weight and the
orbit test for the unit of $U$. Both factors are unchanged. For the two
compatible systems of measures, `LieSumData.quotient_scale` takes
$dt'_c=a\,dt_c$ to $\nu'_c=a^{-1}\nu_c$. Applying
`MeasureTheory.integral_smul_nnreal_measure` to `arthurIntegral` and writing
the scalar action as complex multiplication gives

$$
 \int F_c\,d\nu'_c = a^{-1}\int F_c\,d\nu_c.
$$

This identity uses Lean's total Bochner integral and needs no integrability
hypothesis. In the [class sum](LieIntegral.md) the complex coefficient $w_c$
and the square-root discriminant $\delta_c$ are fixed. Thus

$$
 \sum_c w_c\,\delta_c\int F_c\,d\nu'_c
 = a^{-1}\sum_c w_c\,\delta_c\int F_c\,d\nu_c.
$$

`LieSumData.value_scale` proves this for arbitrary $w$ by distributing the
scalar on the right with `Finset.mul_sum` and comparing summands.

## Stable subtraction

`StableTower.stable_scale` treats any complex scalar $r$ and any two inputs
satisfying $J(i)=rK(i)$ at every node. Write $S_J$ and $S_K$ for their
[stable values](StableTower.md). At node $i$ write $i_s$ for the child and
$n_s$ for the index of a proper parameter $s$. Since `decrease` gives
$\dim(i_s)<\dim(i)$, well-founded induction gives $S_J(i_s)=rS_K(i_s)$
for every such parameter. Expanding both sides with `stable_eq` yields

$$
 S_J(i)=rK(i)-\sum_s n_s^{-1}rS_K(i_s)
       =r\left(K(i)-\sum_s n_s^{-1}S_K(i_s)\right)=rS_K(i).
$$

The equality holds term by term after distributing $r$ over the subtraction
and finite sum. This includes the empty sum at a leaf. Finally, `stableMeasure`
uses `value_scale` with all class coefficients equal to one at each node.
The common centralizer multiplier gives the same $r=a^{-1}$ throughout the
tower, as required by `stable_scale`.
