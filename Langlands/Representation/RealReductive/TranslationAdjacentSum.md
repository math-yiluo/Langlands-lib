# Translation of an orthogonal sum with two terms

`HilbertRepresentation.IsUnitaryTranslation δ π F χ hI` says that \(δ\)
is unitary and admissible and that its Harish-Chandra module is equivalent
to the full generalized \(χ\)-block of \(X_π\otimes F\), where \(X_π\) is
the Harish-Chandra module of \(π\). This combines `IsAdmissibleModelFor`
with unitarity for a specified translation.

`RealReductiveGroup.IsAdjacentLimitSum.translation` starts with an orthogonal
sum \(π=σ\oplus τ\) of two irreducibles. All three original representations
are assumed admissible. Use one finite-dimensional tensor factor and one
central character on an inner type group. Given unitary translations
\(δ,σ',τ'\) of the three representations, with \(σ'\) and \(τ'\)
irreducible, the result is the orthogonal sum \(δ=σ'\oplus τ'\).

The proof uses the exactness and splitting results of `TranslationExactPair`
and `UnitaryExactPair`. To apply exactness to an induction whose space is in
a larger universe than its summands, first take a small isometric model
of \(π\). This is possible by surjectivity of the sum. Its Harish-Chandra
module is equivalent to the original one and inherits admissibility by the
compact intertwining injection. Translate the resulting short exact sequence.
`GKModule.IsEquivalent.tensorCongr` checks both intertwining equations on pure
tensors with independent universes, as in `TranslationEquivalence`.
`GKModule.IsEquivalent.generalizedCentralBlock` then identifies the translated
middle modules. Transport the sequence to the three given models and apply
orthogonal splitting there. In particular no unitary structure on the tensor
factor is required.
