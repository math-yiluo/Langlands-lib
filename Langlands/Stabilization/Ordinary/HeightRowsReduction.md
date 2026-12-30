# From convergence on fixed tori to stable detection

The lemmas in `Langlands.Stabilization.Ordinary.HeightRowsReduction`
separate the density and normalization argument for
[`StableDetectionStatement`](HeightRows.md) from the convergence of the
orbital integrals. They use the definitions of the height domain and ordinary
transfer rows in that module.

## Preservation of the domain

The designated tuple of auxiliary components comes from the global index
`T.aux.index`. Since `V` contains every infinite place, `domain_indices`
identifies its domain with the preimage of the central height image. The
height is a product of the local heights in multiplicative notation.
Consequently, fixing every local height keeps a tuple in the domain
(`tuple_domain_of_height`).

The same domain condition holds for every conjugate occurring in the
stable sum (`targetConj_domain`). First compare a local representative
with the original point. The conjugation in `geometricConjugate` uses the
identity twist. Applying `baseChangeBasePointsEquiv` over the algebraic
closure therefore gives ordinary conjugacy of the two geometric points.
Every frame restricts to the identity on the diagonal by its composition
law and injectivity. This gives the frame version of geometric conjugacy.
Now `Localization.eval_match` for a character matched with itself and
`GlobalKGroup.height_character` from
[`FrameHeights`](../Geometric/FrameHeights.md) give equality of the
local heights. Finally choose representatives of the conjugating cosets.
Normality of the height subgroup preserves membership under their
simultaneous rational conjugation.

## Dense rows and nullity

`exists_regular_seq` uses second countability from the local measure data.
In each subspace of strongly regular points, `TorusDensity` gives a sequence
of strongly `G`-regular points converging to the given point, all with the
same centralizer and the same local height. Taking the terms of equal
sequence index at every place gives the desired sequence of tuples.
`exists_rowTarget` combines the infinite coordinates in one block and
puts each finite coordinate in its own block. No rational image in a source
component is needed to construct this row. Each approximating row is
relevant by preservation of the height condition.

`stableDetection_of_tendsto` assumes convergence of the **unweighted**
stable sums for the realized test along sequences with those two fixed
local data and limit in the height domain. For each regular stable class,
`StableNormalization` gives a lift in the designated component and compares
the sum of the normalized orbital integrals with a scalar times the stable
value there. The comparison applies because `targetRealize_onTarget`
gives the required support. Approximate that lift by the rows above.
At each row the stable value is zero by hypothesis. Each local weight is
positive, so their product is nonzero (`targetWeight_ne_zero`) and the
unweighted sum vanishes too. Uniqueness of limits gives zero for the
unweighted sum at the lift. Multiplication by its weight and the
normalization scalar still gives zero. Finally `N.null` identifies the
simultaneous vanishing for all classes with stable nullity.
