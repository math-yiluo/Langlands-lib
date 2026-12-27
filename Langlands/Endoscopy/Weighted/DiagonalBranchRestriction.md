# Restriction at an auxiliary branch

Let $P$ be an auxiliary branch on either affine chart. Use the fraction
fields $F$ of the deck invariants and $E$ of the cover chart, and a Galois
extension $L/F$ containing $E$. The local field is $K$.

`coverMap` extends the injective chart to $E$ by fractions. On a quotient
of two chart elements, equivariance identifies the action of a local Galois
element with the deck transformation specified by $P$. In particular the
image of $F$ is fixed. Separability of $L/E$ permits a choice `extensionMap`
into the separable closure of $K$ over this embedding of $E$.

After applying a local Galois element to this extension we have another
embedding over the same copy of $F$. By normality of $L/F$ the two embeddings
differ by an automorphism of $L/F$. Injectivity of the chosen embedding
makes these automorphisms multiplicative, giving `restriction`.
`deckProj_restriction` computes its projection by testing on $E$ and using
faithfulness of the deck action there.

For compatible algebra structures over the chart and over the constants,
`extensionAlg` is the chosen extension as an algebra homomorphism over the
constants. Evaluating each basic generator gives `extensionAlg_point`, which
identifies the image of the generic invariant point with the branch values.
