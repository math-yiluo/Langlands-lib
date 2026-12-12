# Traces of permutation-triangular operators on Jacquet modules

Module: `Langlands.BaseChange.Unitary.PrincipalSeriesPermutedTrace`.

Labesse's twisted trace formula for principal series (Duke Math. J. 61, 1990, Proposition 7′)
computes the trace of the generator composed with a regular torus element on the Jacquet
module from a filtration whose graded lines are indexed by Weyl elements and permuted by the
generator. This module proves the linear algebra behind that computation and connects it with
the twisted elementary Jacquet operator of `Langlands.Jacquet.twistedElementaryJacquetAction`.

## Permutation-triangular operators

For a basis `b` of a finite-dimensional vector space indexed by `ι` and a function
`stage : ι → ℕ`, `earlierSpan b stage i` is the span of the basis vectors of stage strictly less
than that of `i`.

- `repr_self_eq_zero_of_mem_earlierSpan`: vectors of `earlierSpan b stage i` have coordinate
  zero at `i`.
- `earlierSpan_mono`, `mapsTo_earlierSpan`: an operator `J` with
  `J (b i) - b (s i) ∈ earlierSpan b stage i` for a stage-preserving map `s` preserves every
  earlier span.
- `trace_comp_eq_sum_fixed`: if moreover `T (b i) - c i • b i ∈ earlierSpan b stage i`, then
  `trace (J ∘ T) = ∑_{i : s i = i} c i`. The diagonal coefficient of `J ∘ T` at `b i` is
  `c i` when `s i = i` and zero otherwise.

## Permuted Jacquet gradings

- `CyclicBorelAction.HasPermutedJacquetGrading.exists_trace`: if a smooth representation `V`
  with an action `A` of the generator has a permuted Jacquet grading with labels `S`
  (`HasPermutedJacquetGrading`, module `SimilitudeSphericalSeparation`), then the operator `J`
  of the grading satisfies `IsJacquetAction A J` and, for every torus element `t`,
  `trace (ρ(t) ∘ J) = ∑ (δ^{1/2} χ^w)(t)`, the sum over the labels fixed by the generator.
- `CyclicBorelAction.trace_twistedElementaryJacquetAction_eq`: if `V` has Weyl-labelled
  Jacquet weights (`HasWeylWeights`) and the Weyl group preserves the compact part of the torus,
  the twisted elementary Jacquet operator `ρ(t) ∘ A` on the vectors of the unnormalized
  coinvariants fixed by the compact part of the torus has the same trace as `ρ(t) ∘ J` on the
  Jacquet module `B.jacquet V`, for every `J` with `IsJacquetAction A J`. The two realizations
  of the Jacquet module are identified by `Jacquet.Localization.trivialEquiv`; the compact part
  of the torus acts trivially (`jacquet_apply_eq_one_of_hasWeylWeights`), so all vectors are
  fixed.

## Provenance

The trace computation is Labesse's (Duke Math. J. 61, 1990, proof of Proposition 7′): the
generator permutes the graded lines of the Bruhat filtration of the Jacquet module, and only
the lines it fixes contribute to the trace. The statements here are the Library's linear
algebra formulation.
