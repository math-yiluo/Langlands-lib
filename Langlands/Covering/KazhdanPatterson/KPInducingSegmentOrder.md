# Ordering dual segments by normalized scalar norms

The aim is to select a permitted enumeration for the multisegment classification whose pointwise dual puts the largest normalized scalar norm first. The sorting argument adapts `KPMultisegment.exists_precedenceOrdered_of_exponent_invariant` to a different comparison function.

For a segment of length $l$ with cuspidal rank $d$, define `weight` to be $t^{2d}$ times the product of the first and last member norms at a fixed nonzero field element $a$. By `KPCuspidalSegment.norm_memberScalarValue`, the member norms form a geometric progression. Pairing each index with its reverse gives the same product as the two endpoints. Multiplying over all indices proves `weight_pow`, namely

$$w^l=(t^{ld}|\operatorname{segmentScalarProduct}(a,\Delta)|)^2.$$

At $|a|<1$ and $t>0$, weak precedence strictly decreases both endpoint norms under invariance of the reducibility exponent on weakly equivalent bases. The ranks agree by support inclusion into the common union after weak replacement. Thus the weight strictly decreases too. By `WeaklyPrecedes.contragredient`, weak precedence reverses on taking duals under uniqueness of the reducibility exponent. `exists_order` sorts by nonincreasing weight of the duals, so no earlier segment weakly precedes a later segment.
