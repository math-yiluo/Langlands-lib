# Compact control of fixed-level Kazhdan–Patterson sections

Given a set \(C\) of idèles, `kpEisensteinCompactRepresentativeSet D C` is the
inverse image in the adelic cover of the products of a diagonal tuple with
entries in \(C\) and a point of the standard compact subgroup.

`exists_kpEisensteinSections_compact_control` gives a compact set of representatives
for all sections of a fixed inducing character. For each point of the adelic
cover, the same representative works for every section. The section norm at
the point equals its norm at the representative times the spherical weight
with exponent \(l+\rho\).

The proof uses the Iwasawa and idèle power decompositions of
`KPEisensteinSectionMajorant` and takes \(C\) to be the compact set of idèle
power remainders. The compatible splitting lifts the upper unitriangular
factor. Removing that lift, the rational
diagonal factor and a lift of the diagonal power factor gives the representative.
The section laws leave only the modulus and inducing character of the power
factor. Their absolute values give the spherical weight.

At positive rank, `kpFixedLevelSectionSpace.continuous_of_compactEnvelopingDerivatives`
gives continuity into the fixed-level model when every enveloping derivative
varies locally uniformly on compact sets. A difference of derivatives is again
an inducing section. The compact representative formula and the spherical
weight bound by matrix height from `KPFixedLevelSectionGrowth` control the
global weighted supremum norm of this difference by its supremum on the compact
set. These weighted derivative norms define the topology of the model.
