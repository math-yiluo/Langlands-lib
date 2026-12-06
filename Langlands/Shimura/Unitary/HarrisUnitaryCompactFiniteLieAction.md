# Differentiating the compact-finite Hilbert action

The Harris matrix group is defined for all `n : ℕ`. For `n ≥ 1` its distinguished factor is `U(n−1,1)` with `K₁ = U(n−1) × U(1)`. It is noncompact for `n ≥ 2`. The other factors are `U(n)`, and all factors are trivial for `n = 0`.

For `R : HarrisUnitaryCompactFiniteRealization L σ`, the compact-finite linear equivalence identifies the compact-finite vectors of the Hilbert representation `σ` with the vectors of a Matsushima summand. The definition `HarrisUnitaryCompactFiniteRealization.lieAction` conjugates the summand's differential by this equivalence. For a compact left quotient, `hasDerivAt_lieAction` identifies this action on real tangents with the Hilbert derivative along every Harris tangent curve. With continuous Hilbert action, `isGKModule_lieAction` equips the compact-finite vectors with a Harish-Chandra module for `harrisUnitaryPair`.

## Proof

The isometry maps an orbit in the original Hilbert representation to the corresponding orbit of a smooth vector in the quotient's `L²` space. It also maps the proposed derivative to the square-integrable class of the Lie derivative on the summand. The real-linear isometry preserves slopes and detects their limits, so `hasDerivAt_harrisUnitary_rightAction` proves the derivative in the original Hilbert norm.

The compact comparison is the identity on the underlying matrices. Equivariance of the smooth embedding and injectivity of the isometry show that the compact-finite equivalence preserves the compact action under this comparison. The adjoint actions agree by `harrisUnitaryStabilizer_adjoint_eq`, and the covariance of the summand therefore transports to the compact-finite vectors. The continuous finite-vector criterion `HarishChandraPair.isGKModule_continuousFinite` then uses this covariance, continuity of compact orbits and the derivative along compact tangent curves.
