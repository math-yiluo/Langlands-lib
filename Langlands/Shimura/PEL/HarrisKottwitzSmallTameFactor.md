# The small tame factor of a split Harris level

`exists_smallTameFactor_of_split` starts with a rational Harris level whose
ordinary subgroup is the product of a given hyperspecial level at \(p\) and
an away subgroup. It assumes that the smallness condition at the rational
level holds at a place away from \(p\). It produces a small tame level with the
specified ordinary away subgroup. Applying
`PrimeLocalHyperspecialLevel.smallProductLevelFunctor` recovers the original
rational level.

The compact open tame factor comes from projecting the ordinary rational
level to the away group. An away element in that projection lifts into the
rational level with component \(1\) at \(p\), by the product hypothesis.
Evaluation of the lift at the chosen smallness place equals evaluation of
the away element there. This transfers the finite-order condition to the
tame level. The product-level equality follows by comparing membership in
the two subgroups.

The result is a consequence of the finite adelic splitting and the
placewise smallness condition in `HarrisPrimeAdelicLevels`.
