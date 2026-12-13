# Contraction and open cells from a strict Iwahori filtration

`BorelData.HasStrictLevel` requires an open subgroup $I$ of the given level and a torus element $t$ with Iwahori contraction and a strict Iwahori filtration at $I$ for the identity automorphism.

`HasStrictLevel.contractsRadical` first uses `IsIwahoriContraction.exists_uniform_exhaust` to send a compact part of the upper radical into $I$ by conjugation by a single power of $t$. Each further conjugation moves the entire set one step down the filtration. Cofinality then places it in any given open subgroup.

`HasStrictLevel.hasCellNeighborhood` applies to a torus normalizer element $x$ for which $x^{-1}$ conjugates the opposite radical into the Borel subgroup. Factor an element of $I$ into a lower, diagonal and upper factor. Moving the first two factors across $x^{-1}$ leaves just the integral upper factor on the right, giving the required neighborhood.

`SimilitudeModel.hasStrictLevel` and `hasStrictLevel_standardLevi` prove the condition for the two matrix models with matrix root data and invertible $2$. Evaluate a regular positive lattice element at the uniformizer. The comparison of root signs with diagonal valuations in `isRegularFor_of_hasMatrixRootData` gives the needed entry inequalities. Both the contraction from the elementary trace level and the strict filtration from `SimilitudeRegularLevel` use this torus element and the same regular level. For a standard Levi the construction uses only entries in its blocks.
