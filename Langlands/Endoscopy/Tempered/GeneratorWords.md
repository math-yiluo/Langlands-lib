# Testing determinant action at one presentation

This is a reduction of the [generator criterion](GeneratorAction.md) to
[local intertwining traces](../Classification/LocalIntertwining.md) or to
[isolated counts](IsolatedCounts.md). It uses the normalizer and character
conventions of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10.

## Letters in a presentation

For a presentation $p$ the predicate `TestLetter` selects the identity,
each residual occurrence generator with trivial Weyl element and one
reflection for each inserted good block. Every such word has trivial
permutation. The component of a residual letter is the residual vector
padded by zero. The component of a reflection is the basis vector of the
first copy of the corresponding block. In the sum over good blocks, only
the reflected block contributes.

`testLetter_covers` uses the bijection of places to locate each target
generator. In a new pair, the two places have the same block class and
hence the same generator in the full component quotient. Their dimensions
also agree, so their determinant parities coincide. This separate parity
check works without assuming that the determinant descends through the
central relation.

## From traces to the determinant action

`Operators.GeneratorTests` requires the traces at these words to vanish on
the complementary component. Under `ALIR` the full-test equality identifies
the trace with the shifted packet distribution. Thus `generatorTests_iff`
gives equivalence to the packet criterion at **any one** presentation.
In the forward direction, equal determinant parity gives the required test
support, and equality in the quotient identifies the weights even after
the Arthur shift. In the reverse direction each selected word has component
zero or a single basis vector.

For an assigned isolation, `Provisional.GeneratorTests` instead requires
vanishing of the unnormalized values at the classes of zero and the
basis vectors on the complementary component. The distribution agreement
and cancellation of the two Arthur shifts give the packet criterion.

`LocalSystem.temperedActions` applies these implications to every tempered
key through the given degree. It uses the [component induction](../Classification/ComponentSystem.md)
hypothesis below that degree and its early steps at equality to obtain
multiplicity one and `ALIR`. At even orthogonal keys the extra inputs are
regular Haar measure, the whole identity component in degree zero and
either one presentation with the trace tests or an assigned isolation
with the analogous tests. The result `EvenAction` includes the twist on
representation models as well as the permutation of packet occurrences.
