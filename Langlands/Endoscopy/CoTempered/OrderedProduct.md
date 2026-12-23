# Ordered orbital data from unshifted product matches

`Langlands.Endoscopy.CoTempered.OrderedProductStatement` is an internal
comparison for the paired-extension normalization of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, §1.10, pp. 30–31, and the Levi comparison
in §6.3, pp. 106–107.

Fix a presentation, Levi factors `F`, signed lifts for the twists `U`, and
involutivity of the twists on the GL entries. Assume `B.TrivialEndpoint`.
For a Weyl element `w`, a residual component `s`, ordered cuts `Y` and
cycle blocks `T`, the first conclusion constructs a homeomorphism `e` from
the product of cycle spaces to the original tuple space. `OrderedProduct.Reads`
specifies every coordinate using the block chart, transport along the label
equality, and the indicated change of sign at the destination.

For any such `e`, `OrderedProduct.Matches` compares a full unshifted Levi
test with a full target test. For each residual regular orbit apply the
source and target residual distributions in the second variable. Pull the
resulting tests back along `e` and the inverse of the target block chart,
respectively. For every tuple of cycle indices the source product sum times
`LeviIndex.ratio` must equal the target product sum. This ratio converts
the residual row conventions to subgroup coordinates. It multiplies the
source side in this definition.

The **assumed normalization** identifies `LeviIndex.pointTrace` with
`LeviIndex.pointTarget` for all these matches whose two residual target
coordinates have identity-component support. This includes arbitrary
source tests and need not be restricted to simple tensors. The conclusion
is an `OrderedLevi.Orbital` with exactly `T` for every residual shift `ε`.
It supplies linear distributions on the full spaces, their prescribed
values on the source and target tensors, and the shifted trace identity
on matches with sums of residual tests. The comparison leaves the original
normalization and the identification of these product matches with the
required endoscopic transfer as separate mathematical inputs.
