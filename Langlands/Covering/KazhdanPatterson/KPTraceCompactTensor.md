# Products and transport of finite translate symmetries

`HasCompactSymmetry` says that a complex function admits some data of the
form `KPTraceCompactSymmetry`. This internal formulation allows each factor
of a product to have its own subgroups and anti-involution. For an integrable
function on a locally compact second countable group with two-sided Haar
measure, `smoothing` applies the finite translate trace-class criterion.

`const_mul` preserves the data and expansion coefficients. `comp` pulls the
data back along a topological group isomorphism, conjugating the
anti-involution and reindexing the sum by the induced isomorphism of finite
subgroups.

`prod` treats a finite family of groups. Take the product subgroups, the
product of the middle factor sets, and the coordinatewise anti-involution.
For each compact translate, multiply the expansion coefficients from all
coordinates. The product of the local sums is a sum over tuples, identified
with the finite product subgroup. A nonzero coefficient has all local
coefficients nonzero, so the local conjugating elements give the required
conjugation of that tuple when the translating element lies in the support
subgroup.
