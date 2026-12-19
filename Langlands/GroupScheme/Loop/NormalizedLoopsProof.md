# Proof of the loop comparison

`Langlands.GroupScheme.Loop.normalizedLoops` proves `NormalizedLoopsStatement`. The restriction of the Laurent series field considered over itself is the original algebra over the power series ring, by extensionality of algebra structures. Evaluating the generic isomorphism there gives an isomorphism on those points. Compose it with `loopCoefficients` to obtain bijectivity.

The identity on the underlying spectrum used by `genericTestIso` shows that changing the target of a loop postcomposes the corresponding point with the same group scheme morphism. For a section, its loop corresponds to restriction along the inclusion of the power series ring into the Laurent series field. This follows on underlying maps from the identity morphism on the disc and `rationalPointEquiv_left`. Naturality of the presentation then gives the character formula for sections.

For the normalized model, `AffinePointComparison.map_points` evaluates the reconstructed map as the given transformation. Compose with the presentation of the normalized group. The inverse presentation cancels, leaving precisely the pullback on character values. Injectivity of the normalized presentation on loops and the formula for sections give the final equivalence.
