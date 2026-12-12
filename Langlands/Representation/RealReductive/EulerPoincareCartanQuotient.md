# The tangent quotient and the Cartan complement

The real Cartan decomposition identifies the quotient by the compact Lie
algebra with its Cartan complement. The complexified identification
`tangentQuotientEquivComplexP` sends a class in `𝔤_ℂ / 𝔨_ℂ` to its projection
in `ℂ ⊗_ℝ 𝔭`. The inverse takes the quotient class of an included vector.
The projection kills `𝔨_ℂ` because the real projection kills `𝔨`, and the
real projection identities extend to pure tensors and their sums.

The theorem `tangentQuotientEquivComplexP_conj` represents the action of
`k⁻¹` following the quotient map of a `𝔨_ℂ`-preserving endomorphism `D` as
`P ∘ Ad(k⁻¹) ∘ D ∘ j`, where `P` and `j` are the projection and inclusion
of the complex Cartan complement. This gives the operator in the
determinant of `lefschetzDensity` directly from the tangent quotient used
in relative cohomology.
