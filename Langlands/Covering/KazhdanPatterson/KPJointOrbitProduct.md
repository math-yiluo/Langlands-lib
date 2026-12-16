# Joint orbital integrals over selected factors

A test at all infinite places can involve a single condition on the sum of the local logarithms. To allow this dependence, `kpJointOrbitFunction` pulls a function of all the individual centralizer cosets back to the centralizer quotient of the product, via `piCentralizerQuotientHomeomorph`.

For a splitting of a group into finitely many selected factors and a complement, `kpJointOrbitProduct` fixes compatible quotient measures on the group and each selected factor. It produces one measure on the complementary quotient that works for every test factoring **between** the selected block and the complement. The integral is the product of the joint integral against the product measure and the complementary integral.

The argument adapts the quotient calculation in `KPTraceOrbitProduct`. Apply `exists_compatible_piLeftQuotient` to obtain a compatible measure on the quotient of the block with the prescribed pushforward. Use the two-factor orbital formula with prescribed Haar measures and `kpTraceOrbitExtension` to represent both functions on their orbits. Change variables by the quotient homeomorphism. The formula uses Lean's total Bochner integral and does not assert integrability.

`kpJointSplitOrbit` also allows the original quotient to come from a group with a split commutative factor removed. As in `KPTraceSplitOrbit`, use the same Haar measure on that factor in the group and centralizer measures, transport the quotient measure by `fullFactorOrbitQuotient`, and apply the preceding calculation.
