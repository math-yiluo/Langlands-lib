# Jacquet stabilization and local coefficient existence for Levi-stabilized integrals

This module restates the three analytic statements of
`Langlands.Representation.Shahidi.JacquetStatements` on the Levi-stabilized Jacquet
integrals of `Langlands.Representation.Shahidi.LeviJacquetIntegral`. Each statement keeps
the binders, universes and hypotheses of the published one and replaces only the Jacquet
and local-coefficient predicates:

| published | restated |
| --- | --- |
| `ShahidiJacquetStabilizationStatement` | `LeviShahidiJacquetStabilizationStatement` |
| `ShahidiLocalCoefficientExistenceStatement` | `LeviShahidiLocalCoefficientExistenceStatement` |
| `ShahidiJacquetAndCoefficientStatement` | `LeviShahidiJacquetAndCoefficientStatement` |

with `IsSourceJacquetFunctional`, `IsTargetJacquetFunctional` and
`IsShahidiLocalCoefficient` replaced by `IsLeviSourceJacquetFunctional`,
`IsLeviTargetJacquetFunctional` and `IsLeviShahidiLocalCoefficient`
(`Langlands.Representation.Shahidi.LeviLocalCoefficient`). The page of `LeviJacquetIntegral`
explains why: the published stabilization over all compact open additive subgroups fails at
ranks `(2, 1)`, and the Levi-stabilized integrals are the ones the classical argument of
Casselman–Shalika and Rodier makes stabilize. The module contains only definitions.

## Source

Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*,
Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`):

- printed page 72: the intertwining integral (0.1), the Whittaker functional (0.2) of
  `I(s, π)` given by the Jacquet integral, the local coefficient (0.3), and the Whittaker
  functional of `I(−s, π')` displayed after (0.3);
- printed page 78: equation (1.1) and the following paragraph, the Jacquet integral over
  a sufficiently large compact open subgroup;
- printed page 103: Theorem 5.1, which in particular gives the existence of the rational
  coefficient after a normalization of measures.

## Common setting

The namespace is `Langlands.PadicField.TopologicalData`; `T` is topological data of a
p-adic field `F`, and `m, n` are natural numbers, the ranks being `m + 1` and `n + 1`. The
statements install the topology, valuation and local-field structure of `T` and the Borel
measurable structure. `ψ` is a unitary additive character with
`T.additiveConductor ψ = 0`, the factors `π₁` of `GL_(m+1)(F)` and `π₂` of `GL_(n+1)(F)` are
generic for `ψ` (`Whittaker.IsGeneric`), and the measures on the radicals are the product
measures `rectangularMeasure ν r c` of additive Haar measures `ν` on `F`. These are invariant
under the Levi unipotent actions (page of `LeviJacquetIntegral`).

## The statements

**`T.LeviShahidiJacquetStabilizationStatement m n`.** For all such `ψ`, all additive Haar
measures `νJ`, `νJ'`, all generic `π₁`, `π₂`, all nonzero standard Whittaker functionals
`ℓ₁` of `π₁` and `ℓ₂` of `π₂`, and all `s ∈ ℂ`:

- there is a linear functional `Λ` on `I(s, π₁ ⊗ π₂)` (`T.ShahidiSourceSpace`) with
  `T.IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ (νJ^((n+1)×(m+1))) Λ`, that is,
  `Λ(f)` is the Jacquet integral (0.2) of every section `f`, stabilized relative to
  `N_(n+1) × N_(m+1)`; and `Λ` is a nonzero standard Whittaker functional of the induced
  representation `T.shahidiSource`;
- there is a linear functional `Λ'` on `I(−s, π₂ ⊗ π₁)` (`T.ShahidiTargetSpace`) with
  `T.IsLeviTargetJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ (νJ'^((m+1)×(n+1))) Λ'`, stabilized
  relative to `N_(m+1) × N_(n+1)`, and `Λ'` is a nonzero standard Whittaker functional of
  `T.shahidiTarget`.

**`T.LeviShahidiLocalCoefficientExistenceStatement m n`.** For all such `ψ`, all additive
Haar measures `ν`, `νJ`, `νJ'` and all generic `π₁`, `π₂`, there is `C ∈ ℂ(X)` with
`T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ (ν^((n+1)×(m+1))) (νJ^((n+1)×(m+1)))
(νJ'^((m+1)×(n+1))) C`: on a right half-plane, `C(q^(−s))` is the local coefficient (0.3)
of every section of `I(s, π₁ ⊗ π₂)`, for all nonzero standard Whittaker functionals of
`π₁` and `π₂`, with Levi-stabilized Jacquet integrals.

**`T.LeviShahidiJacquetAndCoefficientStatement m n`.** The conjunction of
`T.LeviShahidiJacquetStabilizationStatement m n`, the published
`T.ShahidiInducedWhittakerMultiplicityOneStatement m n`, and
`T.LeviShahidiLocalCoefficientExistenceStatement m n`. The middle conjunct involves no
Jacquet integral and is the published statement unchanged.

At `m = n = 0` the Levi unipotent groups are trivial, and the Levi-stabilized predicates
are equivalent to the published ones (`hasLeviJacquetIntegral_zero_zero_iff`,
`hasLeviSwappedJacquetIntegral_zero_zero_iff`).
