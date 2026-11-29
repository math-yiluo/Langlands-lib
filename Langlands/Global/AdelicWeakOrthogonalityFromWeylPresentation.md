# Reduction of weak constant term orthogonality to the normalized Weyl presentation

`wavePacketWeakConstantTermOrthogonality_of_weylPresentation` proves
`WavePacketWeakConstantTermWeylReductionStatement`. Its conclusion is
`WavePacketWeakConstantTermOrthogonalityStatement` for all admissible
compacts. The inputs are meromorphic continuation, imaginary-axis
continuation, weighted packet decay, component pairing integrability,
the characteristic truncation estimate, and the finite Weyl presentation
of the regularized pairing at the identity central translate.

`RegularizedWeakPairingWeylPresentationStatement` specifies the last input.
It starts with the weak constant term pairing expansions on the generic
imaginary parameters and the holomorphic representative of their regularized
sum, with respect to the chosen reference compact. It requires the same
regularized function on a nonzero strictly dominant ray to have the finite
Weyl expression of `HasNormalizedWeylRayPairing`. The retained terms use
the supplied volume factor, which is the inducing parabolic's coroot
lattice covolume in Delorme's normalization. Their spatial sum represents
that factor times the normalized pairing with the weak constant term.
Slice integrability is included. This presentation is a hypothesis of
the reduction.

The proof uses the reference compact provided by the truncation estimate.
The full standard parabolic is handled by
`wavePacketWeakConstantTermTopSingleFormOrthogonalityReduction`. A proper
standard index gives a nonzero positive coroot direction and forces the
matrix dimension to be positive. Choose real coordinates on the full
spectral parameter space and use their complexification for the estimate.
The relative packet limit gives zero against every smooth compact test of
the regularized function at central translate one. The finite Weyl ray
comparison then gives absolute convergence and zero on relative Levi
slices. The unitary central character transports these results to all
positive Levi slices. `wavePacketWeakConstantTerm_of_referenceCompact`
transfers the conclusion to the given admissible compact.

The analytic comparison follows the use of Theorem 7.1, pp. 25–26, and
Proposition 7.8, p. 33, in Lemma 7.11 and at the end of Theorem 7.9, p. 35,
of Patrick Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107. The PDF in
`delorme-2023-spectral-theorem-langlands` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
