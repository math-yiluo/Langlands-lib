# The members of a contragredient genuine segment

The smooth contragredient of a genuine representation twisted by a real
determinant power has the opposite exponent. The same inversion rule for a
finite determinant character preserves weak equivalence. Both identifications
use `SmoothRep.contragredientTwistIso` on the underlying representations.

For `[a,b]` of length `ℓ`, an index `i` is sent to `ℓ - 1 - i` in
`[-b,-a]`. The exponent at the reversed index is the negative of the
original exponent. The twist isomorphism therefore identifies the dual of
each ascending factor with the corresponding descending factor of the dual
segment. Applying these isomorphisms to the classes in `KPSegment.support`
gives the formula for the support of the dual segment as the image of the
original support under the smooth dual map.

The segment convention is from Kaplan, Lapid and Zou, Definition 7.1, p. 1082
(PDF p. 42). The finite determinant twists are from Definition 4.2, p. 1063
(PDF p. 23). The registered source `kaplan-lapid-zou-2023-classification`
has SHA-256 `5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
