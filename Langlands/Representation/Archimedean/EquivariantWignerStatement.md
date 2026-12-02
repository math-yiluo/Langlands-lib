# Wigner's lemma on the group-equivariant relative complex

`EquivariantWignerStatement` is the contracting-homotopy form of Wigner's
lemma for `HarishChandraPair.tensorCohomology`. The coefficient actions of the
group must be compatible with the Lie actions under the adjoint action. The
finite sum `Σ_j a_j ⊗ b_j` is symmetric, infinitesimally invariant, and fixed
by the diagonal group adjoint action. If
`casimirDifference a b π σ = Ω_π ⊗ 1 − 1 ⊗ Ω_σ` is bijective, the cohomology in
any degree is subsingleton.

This is the Casimir comparison underlying Borel–Wallach, Theorem I.5.3(ii),
printed p. 17. Here the hypotheses are on one invariant tensor and the
invertibility of its Casimir difference. The Lie-relative homotopy is
`wignerHomotopy`. Group invariance of the tensor and covariance of the Lie
actions make the contracting homotopy preserve group equivariance, so the
argument applies to the cochains of the given pair without a compactness
hypothesis.
