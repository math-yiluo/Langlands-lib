# Proper Levi parameters from separate block conditions

`LeviSummand.HasSeparateCoefficients` asks that for each block the
restriction to the determinant-power subgroup have a nonzero vector with
finite cyclic coefficients. The vector may depend on the block.

`KPLeviParameter.of_separateCoefficients` uses this condition together with
the localized induction property of a genuine irreducible summand. It
retains the hypotheses of `KPLeviParameter.of_cyclicLeviLine` on the
number of blocks, Mezo's first assumption, compactness of the additive
adele quotient and the comparison of completions.

The deduction uses the surjectivity of the block product enlarged by its
centralizer in `KPLeviAdelicGeneration`. For any one coordinate, remove
that coordinate on the right. The remaining product commutes with the
whole coordinate group. This proves `powerBlockFactor`, and disjoint
coordinates commute by `powerBlockCommute`. Irreducibility on the summand
passes to its own action by restriction. Thus the common vector theorem
`HasFiniteCyclicCoefficients.exists_simultaneous` applies. The inclusion of
the summand into the ambient quotient $L^2$ intertwines each restriction,
so the common vector gives the cyclic Levi line required by the parameter
criterion.
