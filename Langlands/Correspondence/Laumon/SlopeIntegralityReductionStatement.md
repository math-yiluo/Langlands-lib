# Reduction of the integrality of ℓ-adic slopes to its three inputs

This module states `Langlands.Henniart.Laumon.SlopeIntegralityReductionStatement`, in the
universes `u₁, u₂, u₃, u₄` of `Langlands.Henniart.Laumon.SlopeIntegralityStatement`.

## Statement

The implication

`SlopesExactStatement → FiniteInertiaPositiveBreakModelStatement →
FiniteInertiaSwanIntegralityStatement → SlopeIntegralityStatement`,

with `SlopesExactStatement` and `SlopeIntegralityStatement` in the universes
`u₁, u₂, u₃, u₄`, and `FiniteInertiaPositiveBreakModelStatement` and
`Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement` in the universes
`u₁, u₂, u₄` (of the base field, of the separable closure, respectively the finite
extension, and of the representation space). The first two are
stated in `Langlands.Correspondence.Laumon.Slopes` and
`Langlands.Correspondence.Laumon.SlopeIntegrality`; the third, the integrality of the Swan
conductor of a complex representation of the inertia group of a finite extension of local
fields, in `Langlands.LocalFactor.Ramification.LocalSwanIntegralityStatement`.

## Source

Laumon (1987), Théorème (2.1.2.6), p. 153, which Laumon calls a reformulation of the Hasse–Arf
theorem, and Serre, *Local Fields*, VI §2, Theorem 1′ and Corollary 1′, pp. 99–101, for the
integrality of conductors of finite inertia. The implication isolates the inputs of the
argument described in the section "Inputs of the proofs" of the page of
`Langlands.Correspondence.Laumon.SlopeIntegrality`: the finite model of the positive breaks
brings an inertia-stable block of a slope summand to a finite-image representation of the
inertia group, which factors through the inertia group of a finite extension; there the
block has the single upper break `λ`, its Swan conductor is `λ · dim`, and the integrality of
the finite Swan conductor gives the integrality of `λ · dim`. The exactness of the slope
decomposition identifies the fixed spaces of the positive upper groups on a block.

## Declarations used

The module imports `Langlands.Correspondence.Laumon.SlopeIntegrality` and
`Langlands.LocalFactor.Ramification.LocalSwanIntegralityStatement` and uses only their
statements. The statement depends at most on `propext`, `Classical.choice` and
`Quot.sound`.
