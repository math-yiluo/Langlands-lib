# Nonvanishing of the twisted signature test over the real subfield

`realBaseSignatureTest` evaluates a product of compactly supported complex group tests on the infinite group over the real subfield using the signature charts.

For a `RealBaseFactorization` attached to a detecting family, `detectsInfinite_signature` proves `DetectsInfinite` for this product with the twisted tests of `HarrisClozelArchimedeanTests`. The hypotheses include the transfer at infinity from a conjugate self-dual realization with the specified regular highest weight character, the coefficient weight determined by the CM section, and equality of the infinite measure with `realBaseSignatureHaar`. The conclusion gives integrability, trace class and nonvanishing of the trace after composition with the factorization's operator `J`.

## Origin and proof

Apply `complexProductTest_detects`. Strict decrease of the coefficient weights follows from `clozelCoefficientWeight_strictAnti`. The trace hypothesis comes from `distinguishedPair` at the distinguished embedding and from `definitePair` elsewhere. Compose the intertwining identity for `J` with `realBaseSignatureInclusion_twist` to identify the local twist. Finally `exists_signatureFactor` supplies the bounded occurrences of representations of the required infinitesimal characters.
