# Density in the Cartan centralizer of the complex Levi

`ParabolicPair.complexLeviCartanInclusion` is the real-linear map
\(X \mapsto 1\otimes X\) from a Lie subalgebra of the identity component
of the zero Levi to the complexified ambient algebra. Its image is the
family of directions used to define the Cartan centralizer in the
complex Levi.

`ParabolicPair.isClosed_complexLeviCartanCentralizer` proves that the
centralizer of a subalgebra of the identity component of the zero Levi is
closed in the units of the complexified algebra.

For a compact Cartan subalgebra, the theorem
`ParabolicPair.complexLeviCartanCentralizer_identityComponent_dense` proves
that a real polynomial function on the complexified algebra vanishing on
the identity component of the Cartan centralizer vanishes on the whole
centralizer.

The proof uses the finite-family centralizer density lemma in
`HullTorusCentralizerProof`. If \(X\) belongs to a compact Cartan subalgebra,
then \(X^\dagger=-X\), so \(i\otimes X\) is self-adjoint for the positive
conjugate extension of \(\dagger\). The vectors \(i\otimes X\) from a real
basis of the Cartan commute, their real exponentials lie in the complex
full Levi, and their simultaneous centralizer there is the Cartan
centralizer. The complex hull of the full Levi is connected, which gives
the starting density hypothesis.
