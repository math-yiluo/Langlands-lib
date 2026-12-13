# The compact Cartan criterion from parametrization and cusp forms

`Langlands.RealReductive.semisimpleDiscreteSeriesExistenceReduction` proves
`SemisimpleDiscreteSeriesExistenceReductionStatement.{u, v, w} R`. For a
connected linear real reductive group with trivial Lie radical and finite
centre, it derives the compact Cartan criterion from the three hypotheses
of the reduction. Parametrization, coefficient cuspidality and the conclusion
use the same representation universe `w` wherever representations occur.

## Source conventions

Harish-Chandra, *Discrete Series for Semisimple Lie Groups II* (1966),
§39, Theorem 13, printed p. 90, assumes acceptability and states the
criterion as equality of the ranks of `G` and `K`. Wallach, *Real Reductive
Groups I* (1988), §7.7.1, printed p. 259, assumes `G = ⁰G`, considers
coefficients of `K`-finite vectors and states the criterion in terms of a
compact Cartan subgroup. The Lean conclusion uses the Lie algebra version
`R.HasCompactCartan`, the existence of a Cartan subalgebra contained in
`𝔨`. This is the compact Cartan formulation of equal rank. The proof works
directly with that predicate in both directions. The parametrization
hypothesis uses the shifted lattice on the original group, so the proof
requires integrality only of the difference `λ − ρ`.

## Proof

The split central Lie subspace lies in the centre and hence in the radical,
so it vanishes. By `connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot`
and connectedness, `R.zeroGroup` is all of `G`. Connectedness also gives
inner type. For any Borel structure and Haar measure `μ` on `G`, the inclusion
of the full subgroup is an open embedding, so its comap `ν` of `μ` is Haar.
For each irreducible Hilbert representation, `discreteSeriesHilbertCoefficients`
identifies `IsDiscreteSeries R π ν` with unitarity and square integrability
of **all** Hilbert coefficients for `μ`.

* Given such a representation, density of the `K`-finite vectors and
  nontriviality give a nonzero `K`-finite vector `x`. The hypothesis
  `DiscreteCoefficientCuspidalityStatement` applies to the inverse diagonal
  coefficient `g ↦ ⟪x, π(g⁻¹)x⟫`. By unitarity this is the conjugate of the
  forward diagonal coefficient in Lean's inner product convention. At the
  identity it equals `⟪x,x⟫ ≠ 0`. The first conclusion of
  `CuspidalRegularMomentStatement` gives the compact Cartan directly.
* Given a compact Cartan, `exists_regular_half_sum` chooses a positive system
  `Δ` for which zero is dominant. By `isStrictlyDominant_two_rho` each
  positive root pairs positively with `2ρ`, hence also with `ρ` by additivity.
  Applying `regular_shift_of_isDominant` to `0 + ρ` gives regularity.
  The trivial character has differential `ρ − ρ = 0`, which proves the
  shifted lattice condition. This argument also covers an empty root system.
  Apply the realization clause of `SemisimpleDiscreteSeriesParametrizationStatement`
  at `ρ` for `ν`, extract irreducibility and the discrete-series property,
  and use the coefficient comparison in reverse.
