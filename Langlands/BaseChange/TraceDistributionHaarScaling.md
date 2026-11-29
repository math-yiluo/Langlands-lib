# Trace distributions and concordance under a change of Haar measures

The module `Langlands.BaseChange.TraceDistributionHaarScaling` records how the
Library's integrated actions, trace distributions, compatible quotient measures
and concordance relation depend on the choice of Haar measures. Every statement
is an elementary consequence of the definitions: a Haar measure enters these
objects linearly, and two Haar measures differ by a positive scalar. In
Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, I.2.4–I.2.5 (printed pp. 14–18), orbital integrals and
concordance are defined for fixed Haar measures, and the trace identities of
II.6 hold for fixed choices. This module supplies the bookkeeping that moves
such identities from one choice of measures to another.

Throughout, `c`, `s` and `t` are nonnegative reals (`ℝ≥0`), and `c • μ` is the
rescaled measure.

## Integrals and integrated actions

- `Langlands.HarmonicAnalysis.AlgebraicIntegral.integral_smul_measure`: for a
  measure `μ` on a measurable space and a simple function `f` with values in a
  complex vector space, `integral (c • μ) f = (c : ℂ) • integral μ f`. The
  algebraic integral is the finite sum, over the values `x` of `f`, of the
  real measure of `f⁻¹{x}` times `x`. Rescaling multiplies each of these
  measures by `c`.
- `Langlands.Hecke.integratedAction_smul_measure`: for a topological group `G`
  whose open sets are measurable, a measure `μ` that is finite on compact sets,
  a smooth representation `ρ` and a Schwartz–Bruhat function `f`,
  `integratedAction (c • μ) ρ hρ f = (c : ℂ) • integratedAction μ ρ hρ f`. This
  is the previous statement applied to each vector.
- `Langlands.Hecke.integratedAction_smul_measure_eq`: in the same setting,
  `integratedAction (c • μ) ρ hρ f = integratedAction μ ρ hρ ((c : ℂ) • f)`, by
  linearity of `integratedAction μ ρ hρ` in `f`.

## Trace distributions

Let `G` be a Hausdorff, locally compact, totally disconnected topological group
with its Borel structure. Let `μ` be a left-invariant measure on `G` that is
finite on compact sets, and let `ρ` be an admissible representation.

- `Langlands.BaseChange.twistedDistribution_smul_measure`: for every
  endomorphism `A` of the space of `ρ` and every Schwartz–Bruhat function `f`,
  `twistedDistribution (c • μ) ρ hρ A f = c * twistedDistribution μ ρ hρ A f`.
  This is the twisted trace `tr (ρ(f) ∘ A)`. Its proof shows that the
  finite-rank operator `Character.finiteRankIntegratedAction` for `c • μ` and
  `f` equals the one for `μ` and `c • f`. It then uses that the twisted
  distribution is linear in `f`.
- `Langlands.BaseChange.distribution_smul_measure`: the distribution character
  satisfies `Character.distribution (c • μ) ρ hρ f = c * Character.distribution μ ρ hρ f`.
  This is the case `A = 1` (`twistedDistribution_one`).

## Compatible quotient measures

- `Langlands.QuotientIntegration.IsCompatible.smul_ambient`: let `ν` be a
  measure on `H \ G` that is compatible (`IsCompatible`) with a measure `μG` on
  `G` and a right-invariant measure `μH` on the subgroup `H`. Then for
  `c ≠ 0`, `c • ν` is compatible with `c • μG` and `μH`. The proof checks each
  field of `IsCompatible`. The measure `c • ν` is nonzero and regular, right
  translations still preserve it, averages stay integrable, and both sides of
  the integration formula are multiplied by `c`.

## Concordance

- `Langlands.BaseChange.twistedOrbitalIntegral_const_smul`: the twisted orbital
  integral is linear in the function:
  `twistedOrbitalIntegral θ δ ν (c • f) = c * twistedOrbitalIntegral θ δ ν f`
  for a complex scalar `c`.
- `Langlands.BaseChange.areConcordant_of_smul_measures`: let `σ` be an
  automorphism of the `F`-algebra `E` and `l` a natural number. Let `μF`, `μE`
  be measures on `GL_n(F)` and `GL_n(E)`, and let `s ≠ 0`, `t ≠ 0`. If `φ` and
  `f` are concordant (`AreConcordant σ l`) for the measures `s • μF` and
  `t • μE`, then `t • φ` and `s • f` are concordant for `μF` and `μE`.

  Proof: take associated centralizer measures and quotient measures `νδ`, `νγ`
  that are compatible with `μE` and `μF`. By `IsCompatible.smul_ambient`, the
  measures `t • νδ` and `s • νγ` are compatible with `t • μE` and `s • μF`, and
  the association condition does not involve the ambient measures. The
  hypothesis gives `t · TO_δ(φ) = s · O_γ(f)` for the original quotient
  measures, using the Library's `twistedOrbitalIntegral_smul_measure`. This is
  `TO_δ(t • φ) = O_γ(s • f)` by `twistedOrbitalIntegral_const_smul`. The
  vanishing of orbital integrals off the norms transfers in the same way: from
  `s · O_γ(f) = 0` and `s ≠ 0` we get `O_γ(s • f) = 0`.

## Haar measures differ by a scalar

- `Langlands.BaseChange.exists_eq_smul_of_isHaarMeasure`: two Haar measures
  `μ`, `μ₀` on a second countable, locally compact topological group with its
  Borel structure satisfy `μ = c • μ₀` for some `c ≠ 0`. The factor is Mathlib's
  `Measure.haarScalarFactor μ μ₀`, through
  `Measure.isMulLeftInvariant_eq_smul`. It is nonzero because a Haar measure
  gives positive mass to the whole group.
