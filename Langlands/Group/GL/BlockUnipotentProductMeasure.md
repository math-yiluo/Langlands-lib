# Product measures on the upper block radical

The measure `radicalCoordinateMeasure` is the product of a family of measures
on the strictly upper rectangular blocks, transported through
`radicalCoordinates.symm` to the unipotent radical. Suppose the scalars form a
second countable commutative topological ring, with Borel measurable structures
on the ring and radical. If the block measures are sigma-finite additive Haar,
`radicalCoordinateMeasure_isHaar` gives a left Haar measure on the radical.
It applies the coordinate Haar theorem to the finite triangular translation
theorem.

The theorem `radicalCoordinateMeasure_isMulRightInvariant` assumes sigma-finite
additive left-invariant block measures. For a fixed radical element with blocks
\(A_{ij}\), right translation changes the \((i,j)\) coordinate \(X_{ij}\) by

\[
A_{ij}+\sum_{i<k<j} X_{ik}A_{kj}.
\]

The correction is continuous and involves only coordinates of gap \(k-i<j-i\).
The proof applies `HarmonicAnalysis.finiteTriangularTranslation` and transports
the resulting measure-preserving map to the radical.

For a subring \(O\) of the scalar ring, `radicalMatrix_mem_integralSubgroup_iff`
identifies integrality with the condition that each strictly upper block entry
belongs to \(O\). The diagonal blocks are identities and the lower blocks
vanish. The inverse is the adjugate since the determinant is one. Mapping the
adjugate of the same matrix over \(O\) into the scalar ring proves integrality
of the inverse. This equivalence is algebraic. When \(O\) is measurable and
every block measure is sigma-finite,
`radicalCoordinateMeasure_integralSubgroup` computes the mass of the integral
part of the radical as the product of the masses of these block rectangles.

## Provenance

The invariance results use the radical multiplication formula and the
coordinate Haar theorem in `Langlands.Group.GL.BlockUnipotentHaarProof`.
The mass formula uses the entry and inverse formulas in
`Langlands.Group.GL.BlockUnipotentCoordinates`, the characterization in
`Langlands.Group.GL.IntegralSubgroup`, and the finite product measure rectangle
formula.
