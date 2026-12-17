# Toral dilation and changes of root datum

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.1–1.3,
uses scalar dilation on the quotient of the Cartan Lie algebra and passes
from a split pinning to a form described by its based root datum. The
compatibility below is a consequence of the character formula for scalar
multiplication. It allows those two descriptions to use different lattices.

Let $e:P\simeq Q$ be an equivalence of root data with finite root sets.
Over any commutative ring, `ToralDilation.transport` carries a dilation for
$P$ to one for $Q$ by conjugating the two actions along `toralSpaceIso` and
`toralBaseIso`. The construction uses `pullAlong`, the change of coordinates
for an arbitrary multiplicative group action. Its two laws are checked on
scheme points.

The linear formula survives the change of coordinates because both orders
of composition have the same values on each degree-one character. The
cover square in `toralEquivariance` gives equivariance of the transported
cover. Evaluating the two discriminants agrees by the same theorem, and
`e.indexEquiv` identifies the two exponents. These checks extend the
conjugation argument for automorphisms in `ToralTwistDilationProof` to
distinct root data. Finally `baseIso_inv` uses uniqueness in `toralDilation`
to identify the transported action with any specified dilation for $Q$.
