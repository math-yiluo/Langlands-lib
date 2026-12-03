# From Hilbert slice comparison to the mixed tensor comparison

Take an actual cuspidal operator realization over a number field with
compact additive adele quotient. Supply a continuous unitary character
acting as its central character and a unitary form computing the
canonical determinant-band inner product. The original finite operators
intertwine with the mixed finite action along a supplied map whose
underlying values are the original Hilbert embedding.

For a standard additive character and under continuous unitary Whittaker
uniqueness at real and complex places, this gives the archimedean
condition for the mixed tensor comparison. Each fixed-context infinite
slot with a nonzero first restriction has proportional restrictions of
the two mixed Whittaker functionals.

`SliceRestrictionsProportional` expresses the scalar comparison of the
linear maps obtained by composing each Whittaker functional with the
mixed source map and the algebraic slice. For each slice,
`indexedSliceComparison_of_intertwiner` identifies the two actions with
the coordinate restrictions of the completion action. It applies the
indexed comparison to the linear map underlying the intertwiner, using
its agreement with the Hilbert embedding.

The slot of a tensor functional equals its restriction along the
algebraic slice map, as an equality of linear maps. The tensor comparison
lemma therefore uses the same scalar to compare the two slots.
