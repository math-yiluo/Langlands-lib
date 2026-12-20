# Packet detection on a single matching tensor

`Langlands.Endoscopy.Outer.packetDetection` proves `PacketDetectionStatement`
from the prescribed individual evaluations of a supported test \(f\) and its
matching pair \(y\) of connected tests.

## The two connected values

The lemma `connectedValue_of_single` unfolds `Spectrum.connectedValue` as
`Spectrum.distribution` at zero. For a symplectic group the index is one.
Since the Arthur element is zero, the argument of each pairing is the image
of \(0+0\) in the quotient. Every additive character takes value one there.
The distribution therefore reduces to the sum of the prescribed evaluations
over packet occurrences. The hypothesis `Single` gives an occurrence with
value one and forces every other term to vanish. `Finset.sum_eq_single`
then gives one. Applying the lemma to each factor shows that their product
`Endoscopic.value` at \(y\) is one.

## The full family and packet coverage

For each member of the given family, `whittakerTraceCriterion` applies
because the involution preserves the Whittaker data, its square is the
identity, and the space of Whittaker functionals has dimension at most one.
The prescribed equality of the full evaluation with the Whittaker trace
implies `ActsBy`. Thus the evaluation vanishes when that space is zero
and gives the scalar for precomposition by the involution on every functional.

If the family covers the packet, take the one-term combination with
coefficient one and tests \(f,y\) in `DetectsOuterGeneric`. Support and
matching are hypotheses, and the product calculation gives the required
normalization. For each packet occurrence, choose a family member with its
label and rewrite `ActsBy` along that equality. Reducing the sum over
`Fin 1` gives exactly the two required conditions on the full trace.
