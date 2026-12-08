# Inversion of adjacent normalized swaps on complex discrete series

`ComplexDiscreteSeriesAdjacentInverseStatement` is the involution case of
the normalized cocycle for an adjacent pair in an induction of irreducible
admissible complex discrete series blocks. At the level of presentations,
the two successive swaps compose to the identity after clearing the
denominators. This is a case of the composition formula of
Mœglin–Waldspurger, §I.1(1), printed p. 607. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)

The discrete series parameter over \(\mathbb C\) makes each block a
singleton. The pair restriction of the inducing data and the shifted
pair parameter both commute with the adjacent swap. Thus the
rank-two value on a pair slice can be compared with the slice after the
first ambient swap. They agree on the compact subgroup by
`pairSlice_normalized_value`, which determines an induced singleton
section on the whole group.

On the common regular locus of the ambient and rank-two presentations,
the second swap preserves the same comparison. The rank-two composite is
the identity by `complexRankOneInverse`. Evaluating on the pair at the
identity therefore identifies the ambient composite with the input on
every ambient compact argument, which determines the ambient section.
The common regular locus is nonempty because the parameter maps to the
pair and to the permuted parameters are surjective and the denominators
are nonzero entire functions.

On this open set the numerator of the composed presentation agrees with
the identity presentation after clearing denominators. Entire continuation
gives the cleared composition identity everywhere.
`discreteSeriesNormalizedCocycle_complex` combines the adjacent inverse
identity with the length-additive cocycle to obtain the composition formula
for all permutations of complex discrete series blocks.
