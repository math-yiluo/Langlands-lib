# Specialization of the graded Verma trace

The Cartan word polynomial from `CartanVermaWord` takes its values in
`AugmentationLocalization` when evaluated at the root monomials and the
inverses of one minus those monomials. The map to Hahn series recovers the
graded trace. Complex augmentation gives the word value at the eigenvalues
and the inverses of one minus the eigenvalues.

The two evaluations of the localized polynomial are compatible on the entire
enveloping algebra. To prove this, pair the scaled Hahn trace with a complex
linear twisted trace whose values on Cartan words are the scaled complex
evaluations. The two components have the cyclic factors given by the two
images of each localized monomial. The regularity hypothesis ensures that a
fixed basis letter lies in the Cartan subalgebra and that one minus every
nonfixed monomial is invertible. The range criterion in
`TwistedEnvelopingTrace` places the paired trace in the image of the
localization. The center acts by a scalar on the Verma module, so its Hahn
trace is the same scalar times the Hahn trace of the identity. Injectivity
of the localization map to Hahn series transfers this equality to complex
augmentation.
