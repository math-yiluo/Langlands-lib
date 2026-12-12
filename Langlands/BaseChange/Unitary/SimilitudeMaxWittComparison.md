# Topological comparison with the maximal-Witt matrix model

`SimilitudeModel.maxWittMatrixCoordinates` rearranges the product of matrix rings into matrices over the product of the coefficient rings and then changes coefficients. The antidiagonal Gram matrix reverses both indices in the conjugate transpose. Thus compatibility with coefficient conjugation identifies the adjoints, and compatibility on scalars identifies the scalar matrices.

The entrywise formulas give continuity in each direction for the matrix topologies. `SimilitudeModel.maxWittSimilitudesHomeomorph` applies topological transport through the adjoint and scalar rings to obtain a multiplicative homeomorphism on the actual similitude groups. It sends a recorded multiplier to its image under the given scalar equivalence.

This comparison follows from the antidiagonal form in `SimilitudeModel.standardForm` and `FiniteUnitary.maxWittGram`.
