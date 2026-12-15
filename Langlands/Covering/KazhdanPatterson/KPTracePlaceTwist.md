# Paired comparisons with varying covering central characters

`KPTracePlace.UnrestrictedComparisonStatement` derives `HasKPStarTraceProducts` at the distinguished place from normalized summable comparisons with and without that place. Each local covering term has a unitary central character. There is no equality hypothesis on those characters. This strengthens `KPTracePlace.PairedComparisonStatement` using scalar projection and the character extension argument of `KPChangeLiftCentralCharacter`.

## Local adjustment

Suppose two genuine terms have the same prescribed values on scalar power lifts. Their central characters also agree on the kernel by genuineness and nontriviality. The diagonal formula, skew symmetry and radical of the Hilbert pairing imply that a central element with determinant an $n$th power is a product of a kernel element and a scalar power lift. Consequently the quotient of the characters extends to a smooth character trivial on the determinant-power preimage, by `exists_smoothCharacter_extend_center_of_powerLevi` for one block.

Every $n$th power belongs to this preimage, so the extending character has norm one. The lemma `adjust` twists the first term by this character. It remains genuine, irreducible and admissible, retains square integrability modulo center when given, and now has the second central character. Weighting a star test by the twisting character leaves it unchanged by the support condition, hence the covering trace is unchanged. `adjustFamily` chooses a common reference term for nonempty families and treats the empty case separately.

## Product argument

Apply `scalarProjection` to each comparison, then use `Comparison.discrete` on the two resulting subfamilies. At each auxiliary place adjust the combined list to prove the range norm condition for its original star traces. At the distinguished place use the adjusted representations themselves to supply the required common central character. The finite star identities follow from `Comparison.star` by splitting off the distinguished factor and using trace invariance there. The argument only needs trace invariance on star tests.
