# Recovering the finite trace identity

`FiniteTraceIdentity` packages the conclusion of `KPTraceComparisonStatement`
for fixed global and local data. It includes a nonzero coefficient, the
discrete subspaces and their outside lifts, and the irreducible admissible
local models at the selected places. Its quantification over tests retains
matching of the central averages, supercuspidality at the first place,
vanishing of nonelliptic orbital integrals at the two distinguished places,
and singular vanishing at the second. It requires both summability and the
trace identity with the prescribed Haar measures.

`FinitePowerSum.comparison` is a deduction from `comparison_of_isotypic`.
It assumes a weighted identity of finite isotypic products for elliptically
supported test families and the lift property of each discrete subspace.
The isotypic comparison supplies the models and the identity on all
comparison pairs for the sum over copies. For each index the proof repeats
the same subspace and models according to the natural multiplicity, so each
copy inherits the lift. Finally the four conditions on the two families of
functions give the fields of `KPComparisonPair` place by place.
