# Self and iterated relative Jacquet quotients

The relative Jacquet construction in `TwistedLeviJacquet` quotients by
the kernel of the relative Levi projection. At the full Levi the
projection is the inclusion, so the kernel acts trivially.
`relJacquetSelf` sends the class of a vector to that vector.

For nested refinements `D ≤ C ≤ B`, `relJacquetTransitivity` sends the
iterated class `[[x]]` to the direct class `[x]`. Inclusion of standard
radicals and the block diagonal section show that the two successive
radicals act trivially on the direct quotient. Conversely, the
flattened radical comparison identifies the projection of the fine
radical inside `C` with an element of the inner radical. Factoring a
fine radical element into a middle radical element times this
projection's section gives invariance of the iterated class map.
The two maps descend by the universal property of coinvariants and
are inverse on classes. The equality of composite and direct block
diagonal sections gives equivariance for the Levi action.

The two comparisons commute with the descended σ-intertwiners
because both operators send a class of `x` to the corresponding
class of `A x`. These are the unnormalized relative comparisons
used for the composition of Jacquet operations in Rogawski (1988),
Lemma 8.2. The quotient proof uses the same factorization as the
normalized comparison in `RefinementJacquetTransitivityProof`.
