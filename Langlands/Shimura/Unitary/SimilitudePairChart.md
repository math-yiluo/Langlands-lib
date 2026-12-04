# The stabilizer Lie algebra and adjoint actions in the Harris chart

The corrected Harris homomorphism sends \(i\) at each place to \(-i\)
times the signature matrix there. Away from the distinguished place
that matrix is the identity. Since \(1,i\) span \(\mathbb C\) over
\(\mathbb R\), commuting with the homomorphism is equivalent to
commuting with the distinguished signature matrix.

`complexLieChartEquiv_map_centralizer` uses the real chart of the
Kottwitz homomorphism to identify the real stabilizer Lie algebras.
The matrix stabilizer is preserved by real-form conjugation, since
the signature matrix is self-adjoint. Each vector of the complex
stabilizer is a complex linear combination of its real and imaginary
parts there, which proves that the chart maps onto the whole
stabilizer Lie algebra.

`complexLieChartEquiv_complexAdjoint` identifies conjugation in the
algebra with conjugation in the matrices. Conjugation preserves the
multiplier derivative by the identity \(X+X^*=\nu'(X)1\).
`complexLieChartEquiv_archimedeanAdjoint` restricts this identity to
the pair of stabilizers. These are consequences of the charts in
`SimilitudeLieChart` and `SimilitudeStabilizerChart`.
