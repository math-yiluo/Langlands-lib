# The ascending chain condition for Harish-Chandra translation

`GKModule.stableLatticeEnvelopingEmbedding` sends a jointly stable subspace to the
same subspace viewed as a module over the complex enveloping algebra. It uses
`representationSubmodule`, which extends stability from Lie algebra elements to
the entire enveloping algebra. The order on both sides is inclusion.

`GKModule.wellFoundedGT_of_isFinitelyGenerated` pulls back the ascending chain
condition across this order embedding. Its input is finite generation over the
enveloping algebra, which is Noetherian by `envelopingNoetherian`.

`GKModule.isFinitelyGenerated_translation` applies `moduleFinite_tensorLieAction`
to the original module and the finite-dimensional factor. The inclusion of the
joint generalized central eigenspace commutes with the Lie action, so
`isFinitelyGenerated_of_injective` gives finite generation of that eigenspace.
Together these results give the ascending chain condition on the translated
block without any finite-length or admissibility hypothesis.
