# The generic member and its component character

`factorPairing` proves [FactorPairingStatement](FactorPairing.md), a
conditional form of the argument for AGIKMS, Corollary D.1.3, at a
connected tempered packet over a $p$-adic field. The two conclusions at
the given Whittaker datum are `UnitMultiplicity` and `GenericAt`.

Apply `principalCalibration` to the source using the table presentation,
temperedness, ECR1 and the supplied principal data. This gives the first
conclusion. Each space of Whittaker functionals has dimension at most
one, and exactly one packet member admits a nonzero functional. To
obtain `GenericAt`, split according to the size of the nonempty packet.

## A singleton

Let $i$ be the unique generic index given by `UnitMultiplicity`.
Surjectivity of the label map gives an index $j$ with label $0$ in
`AddChar`, the character with constant value one. Since the packet has
size one, $j=i$. Write any component element as the image of an additive
class under the packet's equivalence. The trace formula `ClassicalPacket.trace`
identifies its trace at $i$ with the value of this trivial character.
This proves the pairing assertion without a proper split.

## More than one member

Apply `factorStep` with the individual functional bound from the source
calculation. For each connected sign with nonzero class in the full
quotient, take the chosen split, the given membership of both keys in
the table domain, `ProductECR` and `TableFactorInputs`. The two remaining
implications ask for `AllUnit` when the respective key is tempered. For
each side and every Whittaker datum, apply `principalCalibration` with
that side's presentation, ECR1 and principal data under the indicated
temperedness hypothesis.

This use of principal tests on the two factors avoids any induction on
the cardinality of the product packet. The argument retains the local
analytic inputs and the product character identity at the source.
