# The unitary norm theorem over number fields

The theorem `Langlands.CentralSimple.numberFieldUnitaryNorm.{u}` proves
`Langlands.CentralSimple.NumberFieldUnitaryNormStatement.{u}` in every universe `u`.
[Statement](NumberFieldUnitaryNormStatement.md)

The Lean proof applies `numberFieldUnitaryNormReduction` to
`numberFieldUnitaryEmbedding` and `numberFieldUnitaryNormTorus`. The torus theorem
uses the local norm hypotheses to supply a field with involution and a unitary
element of field norm \(z\), together with local embeddings at every place.
The embedding theorem gives a global embedding that intertwines the involutions,
so the image of the element is unitary. The field has degree equal to the
reduced degree of the ambient algebra. The reduction therefore identifies
the image's reduced norm with the element's field norm \(z\).
[Reduction](NumberFieldUnitaryNormReduction.md)

This is the assembly step in Platonov and Rapinchuk, *Algebraic Groups and Number
Theory* (1994), Theorem 6.28, printed pp. 363–368, with the passage from the
embedding to the desired norm on p. 366.
