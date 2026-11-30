# Integrality of ℓ-adic slopes: proof

Module `Langlands.Correspondence.Laumon.SlopeIntegralityProof`. The theorem
`Langlands.Henniart.Laumon.slopeIntegrality` proves
`Langlands.Henniart.Laumon.SlopeIntegralityStatement` (module
`Langlands.Correspondence.Laumon.SlopeIntegrality`; Laumon 1987, Théorème (2.1.2.6), p. 153) at
its universe parameters `u₁`, `u₂`, `u₃`, `u₄`.

## The statement

Let `K` be a nonarchimedean local field, `Ω` a separable closure, `ℓ` a prime different from the
residue characteristic, `H` a group with a topology and an embedding `f : H →* (Ω ≃ₐ[K] Ω)` whose
range contains the absolute inertia group, and `A` a continuous ℓ-adic representation of `H`
defined over a finite extension of `ℚ_ℓ`. Then

1. every slope of `A` (every `μ` in `slopeSupport f A`) is rational;
2. for every real `μ` and every subspace `W` of the slope summand `slopeSummand f A μ` stable
   under the elements of `H` mapped into inertia, `μ · dim W` is an integer;
3. the Swan conductor `ladicSwan f A` is a natural number.

## Proof

The theorem is the application of
`Langlands.Henniart.Laumon.slopeIntegralityReduction`, which proves
`SlopeIntegralityReductionStatement` (module
`Langlands.Correspondence.Laumon.SlopeIntegralityReduction`; the mathematical argument is
described on that module's page), to the three published proofs of its hypotheses, in the
universes of the target:

- `Langlands.Henniart.Laumon.slopesExact : SlopesExactStatement.{u₁, u₂, u₃, u₄}`
  (module `Langlands.Correspondence.Laumon.SlopesProof`): exactness of the slope
  decomposition, of which the reduction uses the finiteness of the set of slopes, the
  `H`-stability of each slope summand and the purity clause `V_μ ∩ V^{G^μ} = 0` for `μ > 0`;
- `Langlands.Henniart.Laumon.finiteInertiaPositiveBreakModel :
  FiniteInertiaPositiveBreakModelStatement.{u₁, u₂, u₄}`
  (module `Langlands.Correspondence.Laumon.FiniteInertiaPositiveBreakModelProof`): a
  continuous ℓ-adic representation of inertia has a finite-image model with the same rank and
  the same dimensions of fixed vectors under `G^u`, `u > 0`;
- `Langlands.Ramification.Local.finiteInertiaSwanIntegrality :
  Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement.{u₁, u₂, u₄}`
  (module `Langlands.LocalFactor.Ramification.LocalSwanIntegralityProof`): the Swan conductor
  `inertiaSwanConductor` of a finite-dimensional complex representation of the inertia group of
  a finite extension `L/K` of a nonarchimedean local field, with `localTopologicalData K L`, is a
  natural number (Serre, *Local Fields*, VI §2, Theorem 1 and Corollary 1′).

`slopeIntegrality` depends at most on `propext`, `Classical.choice` and `Quot.sound`.
