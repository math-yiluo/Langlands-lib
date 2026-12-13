# Regular matching on a proper standard Levi

`similitudeRegularLeviProductMatching` proves `SimilitudeRegularLeviProductMatching` for a field coefficient algebra. It suffices that the standard Levi be proper. The additional minimality condition in the statement is unnecessary for this step.

First use the two bijections of representatives and the given equalities of centralizer measures to express both signed orbital integrals as Levi sums with the same ambient reference measure. The field condition gives a single block shape, invariant under reversal. Expand each bi-invariant test as a finite linear combination of level double cosets.

If the shape has a middle block, `leviSum_eq_middle_of_smaller` applies the matching hypothesis to that block. Properness makes its rank strictly smaller, and positivity makes it nonzero. The leading general linear factors use the general linear fundamental lemma through the imported orbital evaluation results, so no additional use of the general linear hypothesis is needed here.

If there is no middle block, take a rank-one field orbit at the multiplier and transport its centralizer measure to the scalar units. Together with the leading field orbits this gives a product reference measure. Haar uniqueness gives a single positive scale relating it to the ambient reference. `ordinaryMultiplier_sum` and `twistedMultiplier_sum` project the two sums with this same scale. The scalar norm fibre has at most one twisted class, including the possibility of an empty fibre. `matchesMultiplierSums_of_levi` gives equality of the projected sums for the Levi norm pair. Cancelling the scale proves the assertion for the original measures.
