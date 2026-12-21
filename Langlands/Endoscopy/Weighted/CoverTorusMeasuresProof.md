# Lie product normalization on the covering stabilizer

`RationalLie.coverTorusMeasures` proves `CoverTorusMeasuresStatement`.
Write $Z$ for the central torus, $S$ for the stabilizer of $X$ in $H(F)$,
and $T$ for the stabilizer of $Y$ in $G(F)$. The measure on $Z(F)$ is fixed
by the integral model and the measure on $T$ is given. The proof chooses
the measure on $S$ by comparing three local charts.

## The two torus charts

Use `TorusChart.exists_chart` on $Z$ and on the maximal torus representing
the centralizer of $X$ in `RegularTorus X`. For the latter torus, with
inclusion $t$, `stabilizerStatement` identifies its rational points with
$S$ as topological groups. In particular $S$ is commutative.

`range_commutant` identifies the range of $dt$ with the kernel of
$\operatorname{ad}(X)$. The tangent space of the represented subgroup is
the range by `SubgroupFunctor.lie_eq_range`. In finite coordinates the
equation for membership in that tangent space says that the adjoint
differential vanishes. This differential is the bracket with $X$ in the
same coordinates, and the coordinate map is injective. The differential
of the inclusion is injective as well. Its inverse on its range is
continuous because it is the restriction of a linear left inverse between
spaces with the module topology.

Transport the chart through these identifications. `IsLieExponential.map`
along $t$ gives the required graph in $H$. This construction uses small
neighborhoods on the two tori, so the group bound in the statement is
unneeded.

## Restricting the product to the stabilizers

Let $f(z,h)=i_Z(z)i_H(h)$ be the homomorphism in the central reduction.
By `CoverReduction.center` and `IsStabilizer`, the conjugated product

$$r(z,s)=a f(z,s)a^{-1}$$

maps $Z(F)\times S$ into $T$. The étale fiber comparison
`EtaleProductFibers.bijOn` applies by adic completeness of the integer
ring. It gives a bijection from the product of the first congruence
subgroups of $Z$ and $H$ to the first congruence subgroup of $G$.
Thus $r$ is injective on the corresponding open subgroup of $Z(F)\times S$.
For $t\in T$ with $a^{-1}ta$ in the first congruence subgroup of $G$, lift
$a^{-1}ta$ to $(z,h)$ there. Removing the conjugated central factor leaves
$a i_H(h)a^{-1}\in T$, so $h\in S$. This proves that the image of $r$
contains an identity neighborhood in $T$.

The stabilizers are closed. Local compactness and second countability of
rational points give the hypotheses of `SubgroupExp.open_hom`, making
$r$ open. Apply `SubgroupExp.post` to the product chart and the indicated
open subgroup. The function of the resulting chart on $T$ is the conjugated
product of the two exponentials, including on its restricted source.

## Fixing the scalar

The Lie spaces have the topology of finite products of $F$ by choice of
basis. The commutant is closed as a kernel of a continuous linear map.
These facts give the locally compact, second countable Hausdorff spaces
needed for `SubgroupExp.volume`.

First compare the chart on $Z(F)$ with additive Haar measure, absorbing
the positive factor into a measure $dx$ on its Lie space. Do the same on
$S$ starting with a Haar measure $ds_0$, obtaining $dy_0$ on the
commutant. For the chart on $T$ the given measure of each open image is
then $b$ times the $dx\times dy_0$ measure of its source set, with
$b>0$. Set

$$ds=b\,ds_0,\qquad dy=b\,dy_0.$$

The second chart still preserves volume and the product measure is exactly
$b(dx\times dy_0)$ by `Measure.prod_smul_right`. The three comparisons
now give the measured charts. Left invariance of $ds$ implies right
invariance because multiplication on $S$ is commutative.
