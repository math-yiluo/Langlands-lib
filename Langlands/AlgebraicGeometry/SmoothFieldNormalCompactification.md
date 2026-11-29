# Normal compactification of smooth connected schemes over a field

For a smooth connected separated quasi-compact scheme over a field,
`smoothFieldNormalCompactification` takes a dense Nagata compactification and
normalizes its ambient scheme in the original open scheme.
`Scheme.Hom.isOpenImmersion_toNormalization` gives the open immersion into
the normalized scheme. Relative normalization commutes with smooth base
change along the original open immersion, and the normalization of its
self-pullback isomorphism is trivial. Finiteness over the original proper
ambient scheme gives properness of the normalized scheme.

The smooth connected source is regular and integral. Its local
rings are integrally closed. Relative normalization in that source yields an
integral scheme with integrally closed local rings, with the original source
as a dense open subscheme. These are the conclusions of
`smoothFieldNormalCompactification_geometry`.

This is the compactification and normalization step in §3 of Brian Conrad's
*A Modern Proof of Chevalley's Theorem on Algebraic Groups*. The construction
uses the Nagata compactification and normalization theorems from the
`WeilConjectures` package, including `denseCompactification` and
`Scheme.Hom.isFinite_fromNormalization`.
