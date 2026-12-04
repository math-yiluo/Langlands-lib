# Discrete actions on homogeneous spaces with compact stabilizer

Let \(G\) be a topological group, \(K\) a compact subgroup and \(\Delta\)
a subgroup acting on \(G/K\) by left translation. The module proves
three general facts about this action.

`properlyDiscontinuousSMul_of_isCompact_subgroup`: if \(G\) is Hausdorff
and \(\Delta\) is discrete, then \(\Delta\) acts properly discontinuously
on \(G/K\). The projection \(G\to G/K\) is proper, because it is closed
for compact \(K\) and each of its fibers is a translate \(aK\). To test
whether a translate of one compact set in \(G/K\) meets another, lift both
sets along this proper projection. Every translating element then lies in
the product of the second lift, \(K\), and the inverse of the first lift.
This product is compact, so its intersection with the closed discrete
subgroup \(\Delta\) is finite.

`isCoveringMap_homogeneousOrbitProjection`: if moreover \(G\) is locally
compact and \(\Delta\) is torsion-free, then the projection
\(G/K\to\Delta\backslash G/K\) is a covering map. Proper discontinuity
makes point stabilizers finite. In a torsion-free group a finite subgroup
is trivial, so the action is free. Mathlib's
`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul` then
gives the covering map. This is the proper and free action argument in
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., Chapter VII, §2.1,
printed p. 139 (`borel-wallach-2000-continuous-cohomology-2nd-ed`,
SHA-256 `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`).

`compactSpace_leftQuotient_of_homogeneousOrbit`: if
\(\Delta\backslash G/K\) is compact, then so is the left quotient
`LeftQuotient Δ`. The map \(\Delta\backslash G\to\Delta\backslash G/K\)
is proper. It is closed, because the preimage in \(G\) of the image of a
closed set is its right saturation by \(K\), and this saturation is closed
for compact \(K\). The fiber over the class of \(a\) is the image of
\(aK\) in the left quotient, which is compact. The preimage of the whole
compact double quotient is therefore compact.
