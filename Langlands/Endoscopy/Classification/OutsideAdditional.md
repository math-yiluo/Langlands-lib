# Additional finite tests on the complementary subgroup

This is an internal admissibility step for the local variations in the
discrete comparison of Arthur §7.4 and Mok §8.4. Write $l$ for the places
removed first, and $j$ for an additional family of finite places disjoint
from $l$. Let $Y$ be the adelic subgroup with trivial coordinates at $l$,
and $Z$ its subgroup with trivial coordinates also at $j$.

Assume the ordinary twist and a trivial central subgroup. The coordinates
on $Y$ use the actual local identifications at $j$ and the projection onto
$Z$ dropping those additional factors. For an outside space `T` on $Z$,
`RemainingTests` requires compact support of its product span on $Z$ and
adelic smoothness with a Hecke bound after pullback through both projections.

`OutsideAdditionalStatement` asserts that every member of the tensor span
`A.testSpan T` satisfies `ComplementaryTest` for $l$. Thus inserting the
finite tests gives compact support on $Y$ and preserves the required
smoothness and bounds after pullback to the full group. The central
transformation condition is trivial in this setting. No factorization of
a distribution is assumed here.
