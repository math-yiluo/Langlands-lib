# From stable counts in large degrees to a Lie integral identity

This module combines the stable case of the argument in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Corollary 8.1.14, with the volume
calculations of Proposition 8.2.5 and Corollary 8.2.10. It gives a local
step in the method of §8.6.8 as invoked in §8.8.7.

Start with `ReductiveLieOrbit.PicardData` for the integral Lie test. Write
$U$ for the integral subgroup of the centralizer, and $P$ for the quotient
of the extended centralizer by the extended integral points.
`PicardData.Extensions` supplies `PicardPowers` for **this** action with
its original automorphisms $s,\tau$, together with the assumption that the
fixed field of the coefficient automorphism is the ground field. It includes
a component homomorphism $q$ and finiteness in every positive degree.
`Extensions.neutral` is the inverse image $B$ of $\ker q$ under the map
from rational centralizer points to $P$.

In degree one the fixed-kernel factor is $a=\#(\ker q)^s$. The Lang
hypothesis of the original Picard data and the fixed-field condition
allow `componentOpen_compact` and `componentOpen_volume` to prove
compactness of $B$ and $a\,dt(U)=dt(B)$. Write $m$ for the stable groupoid
count and $I$ for the stable Lie integral. The lemma `Extensions.mass_one`
uses `PicardPowers.mass_one` and `PicardData.count_eq` to obtain
$$
a m = a\,dt(U) I = dt(B) I.
$$
For two presentations, `mass_one_eq_iff` cancels the common positive finite
volume assuming $dt(B)=du(B')$. For measures matching under a given
centralizer morphism, `mass_one_eq_iff_balanced` then invokes
`PicardData.balanced_iff`. Thus equality of the products is equivalent to
`BalancedPicardCount` for the original integral models, with both relative
indices and the kernel term.

`balanced_of_tail` applies `PicardPowers.mass_eq_of_tail` at degree one.
It requires uniform trace formulas over one embedded field and equality of
the products for all sufficiently large positive degrees. The identification
of the component homomorphisms, the equal volumes of $B,B'$, the trace
formulas and the large-degree equalities are inputs to this reduction.
