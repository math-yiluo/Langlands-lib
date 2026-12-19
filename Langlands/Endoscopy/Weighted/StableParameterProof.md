# Proof of the stable parameter comparison

`TameFrame.representative` takes a geometric representative of the
image of a tame orbit and writes it as a Levi Weyl translate of the
image of a tame point. The same translate of the tame point has the
required geometric image. Thus testing every geometric representative
introduces no further conditions.

`TameFrame.fixed_iff` compares one automorphism of the tame field and
one of the separable closure that restricts to it. Acting on values
commutes with inclusion, and the lattice automorphism is the same
on both sides. The representative lemma gives one implication, and
injectivity of `geometricOrbit` gives the reverse implication.

In `TameFrame.stable_iff` an absolute Galois element restricts by
normality and the coverage hypothesis supplies a tame operator.
Conversely each automorphism realized by a tame operator lifts by
surjectivity of normal restriction. `MatchesQuotient` identifies the
two actions on the lattice for either argument.

The equivalence in `stableParameter` is now induced by inclusion.
Regularity persists upon inclusion by injectivity. Surjectivity
uses the regular tame lift from `tameRepresentative` and the fixedness
equivalence. The prescribed values on orbits imply uniqueness.
`IdentifiesParameters.integral_iff` computes integrality by applying
`RegularParameter.integral_iff_inPiece` to any tame representative.
