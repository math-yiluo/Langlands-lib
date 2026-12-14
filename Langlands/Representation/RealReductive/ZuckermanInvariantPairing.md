# Invariance of the integrated exterior pairing

This module combines the Haar form on representative functions with the exterior pairing on relative Lie algebra cohomology. It supplies a criterion for the unitarity step of the compact Cartan construction.

For a coefficient map, postcomposition commutes with insertion and with parity. Induction on the argument list therefore transfers a pairing identity for two coefficient maps to the exterior pairing. The same induction works for a skew-adjoint pair. Applying these identities to homogeneous cocycle representatives proves both laws for the induced cohomology maps.

For an invariant Hermitian coefficient form, a conjugation-stable relative subalgebra and an argument list satisfying the bracket condition, `haarExteriorPairing` uses compact conjugation and the integrated coefficient form. Right translations preserve the pairing. The twisted Lie operators satisfy the skew-adjoint identity with complex Lie conjugation. Both laws hold between any two degrees.

In one degree, `haarExteriorPairing_unitarizable` assumes that after scalar normalization the diagonal values have strictly positive real part away from zero. The Hermitian part has the same real diagonal and retains both invariances. Reversing the arguments gives the conjugate-linear first argument used for invariant positive forms. Conjugation fixes the real Lie algebra, so the skew-adjoint identity gives infinitesimal unitarity. Positivity remains a hypothesis here.
