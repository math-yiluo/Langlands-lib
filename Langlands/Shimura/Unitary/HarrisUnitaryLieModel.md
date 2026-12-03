# The real matrix Lie algebra of the norm-one group

The exponential Lie model consists of the matrices satisfying the skew equation
\(\sigma X=-X\), where \(\sigma\) is the product of the signature adjoints.
`IsHarrisUnitaryTangent.hasDerivAt_matrix` assembles entrywise derivatives in
the operator norm using the continuous linear map from the entry coordinates.
Differentiating \(g(t)\sigma(g(t))=1\) proves the skew equation. Conversely,
the signature adjoint commutes with the matrix exponential, by conjugation
and the star identity for the exponential. For skew \(X\), this turns
\(\sigma(\exp(tX))\) into \(\exp(-tX)\), so the exponential lies in the actual
norm-one group. `isHarrisUnitaryTangent_exp` differentiates this exponential
curve and recovers the original tangent.

`commutator_mem_harrisUnitaryLieModel` shows that the exponential model is
closed under the ambient matrix commutator \(XY-YX\): the adjoint reverses
multiplication, so \(\sigma(XY-YX)=(-Y)(-X)-(-X)(-Y)=-(XY-YX)\).
`harrisUnitaryAdjoint_smul` gives its conjugate linearity on complex scalars,
\(\sigma(cX)=\bar c\,\sigma X\), directly from the signature matrices.
`harrisUnitaryMatrix` names the ambient matrix of a group point, and
`harrisUnitaryExp_zero` records that the model exponential sends \(0\) to the
identity.

The matrix calculation identifies the real Lie algebra used for right
translation differentiation in Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second
edition, VII.1.6, printed p. 139. The norm-one matrix group and its tangent
relation are those of `HarrisUnitarySmoothQuotient` and
`UnitaryArchimedeanCoefficient`. The Borel–Wallach source ID is
`borel-wallach-2000-continuous-cohomology-2nd-ed` and the retained PDF SHA-256
is `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
