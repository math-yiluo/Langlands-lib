# Assembly of finite and archimedean transfer rows

For Arthur, *A stable trace formula I*, §4, pp. 61–62, fix ordinary
and stable orbital data on the two [test families](PlaceTests.md).
`PlaceMatching` further specifies at each place the strongly regular rows,
image relation, normalized factors and representatives of matching
rational classes from [LocalMatching](LocalMatching.md).

`family` uses a single [matrix at infinity](JointMatching.md) and one
local matrix for each finite place. `LocalMatch` and `JointMatch` express
classical orbital matching with full factors. `finiteMatch_iff` and
`jointMatch_iff` convert to the normalized coordinates of
[MatchingTensor](MatchingTensor.md). `matchesAt_pure` first multiplies
the individual equations at infinity and then uses the finite tensor
product equations. It requires a finite set containing all infinite places
and local matching at every place of that set.

The analytic inputs in `LocalTransfer` are existence of a classical
match and determination of all stable orbital forms by the strongly
regular rows. They apply to individual finite places and to the entire
joint smooth space at infinity. `FundamentalLemma` asserts classical
matching of the units outside the exceptional set. Given good data there
on both sides, `inputs` uses the unit characterization and the conversion
of classical equations to obtain the local hypotheses for the linear
transfer on orbital quotients. This assembly leaves the local theorems
and the identification of the geometric loci and factors as separate
inputs.
