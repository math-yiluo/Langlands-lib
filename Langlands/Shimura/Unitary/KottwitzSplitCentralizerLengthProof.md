# The split ranks of semisimple split-chart centralizers

The theorem `splitChartCentralizerLength` proves `SplitChartCentralizerLengthStatement`.
It applies each assumed semisimple unit-group split-rank formula to the corresponding
centralizer model using the natural affine-point equivalences in
`KottwitzSplitCentralizerPoints`.

The ordinary chart commutant is a product of the upper matrix commutants and the
base field. The geometric semisimplicity and the stable conjugacy imply
semisimplicity of each upper matrix on its column space. The semisimple matrix
commutant theorem then gives semisimplicity of each commutant.

The ordered norm is conjugate in the extension point group to the scalar
extension of the chosen base point. The base-change theorem for a commutant
identifies the norm commutant, up to conjugacy, with the scalar extension of the
ordinary commutant. This scalar extension is semisimple since the field
extension is separable. The twisted adjoint is chart Frobenius followed by
conjugation by the chart value of the extension point. Raising it to the
extension degree gives conjugation by the ordered norm. Its restriction to the
norm commutant has finite order and has the same fixed algebra as the twisted
adjoint on the entire extension chart. In characteristic zero this restriction
acts semisimply, so the fixed-algebra theorem gives semisimplicity of the
twisted chart centralizer algebra.

Both chart algebras are finite-dimensional over the base field because there
are finitely many upper places and the coefficient fields are
finite-dimensional. Their centralizer subalgebras inherit finite-dimensionality.
