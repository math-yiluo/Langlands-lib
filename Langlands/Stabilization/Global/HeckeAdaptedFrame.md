# Choosing a frame for the spectral comparison

For a connected reductive group with an adelic twist `D` and a maximal
compact subgroup `K` at infinity, `D.TraceFrame K` combines two properties
of **the same** finite family of tangent vectors. The vectors span, the
negative directions come from smooth curves in `K`, and the signed sum of
squares is central. Moreover this central element is the Casimir for a
form given in complex place coordinates by a nonnegatively weighted sum
of matrix traces.

`nonempty_traceFrame` starts with a closed rational matrix representation
from `affineLinearEmbeddingStatement`. Applying `adelicAdaptedCasimirWithForm`
to that representation gives both the adapted family and the Casimir
identity for the scalar extension of its real trace form. The formula
`traceForm_placeMatrix_complex` identifies this extension with the weighted
sum for the corresponding `complexifiedPlaceRepresentation` at each
coordinate. The sign condition follows from `traceWeight_nonneg`.
`traceFrame` chooses such a family independently of the spectral radius.

For `HeckeDiscrete`, `SpectralFrame.ofMaximalCompact` uses
`HasTraceCasimir.hasCartanCasimir` to obtain the Cartan comparison. It
requires the twist and spectral norms to agree across levels (`CommonNorms`)
and the height estimate `CanonicalHalfMass` for the chosen family.
`SpectralFrame.ofCompactMaximal` deduces the latter from compactness of the
canonical quotient using `canonicalHalfMass_of_compact`.

`HeckeSystem.SimpleFamily.framesOfMaximalCompact` and
`framesOfCompactMaximal` apply these constructions group by group on the
simple indices. They supply the `Frames` used for the spectral bounds
and character inputs in `HeckeFamilyFrames`. In the general case the
height estimate remains a hypothesis.
