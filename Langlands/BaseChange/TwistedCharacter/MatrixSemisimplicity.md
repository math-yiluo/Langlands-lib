# Semisimplicity under matrix conjugation and change of field

`Langlands.BaseChange.IsSemisimpleMatrix` is semisimplicity of the endomorphism
of column vectors defined by a square matrix over a field.
`isSemisimple_toLin'_diagonal` uses the squarefree product
of the linear factors at the distinct diagonal entries to annihilate the matrix.
`isSemisimple_toLin'_conj_iff` uses the linear equivalence on column vectors
induced by the conjugating matrix.

`isSemisimple_toLin'_map_iff` assumes the original field is perfect. For ascent,
the separable minimal polynomial maps to a separable annihilating polynomial.
For descent, matrix polynomial evaluation commutes with the field embedding.
If a power of a polynomial annihilates the original matrix, the squarefree
minimal polynomial of the extended matrix shows that the image polynomial
already annihilates that matrix. Injectivity gives annihilation over the
original field. Consequently its minimal polynomial is radical and squarefree.

The proofs use the squarefree-annihilator criterion and linear conjugation
invariance of semisimplicity for finite-dimensional endomorphisms.
