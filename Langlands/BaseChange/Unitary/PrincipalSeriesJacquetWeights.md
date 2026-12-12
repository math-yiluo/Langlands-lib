# Generalized weights of Jacquet modules with a cyclic action

Module: `Langlands.BaseChange.Unitary.PrincipalSeriesJacquetWeights`.

For a representation `V` with an action `A` of the generator of a cyclic Borel action `σ`
(`CyclicBorelAction.Intertwiner`, module `SimilitudeSphericalSeparation`) and the induced
operator `J` on the Jacquet module `B.jacquet V` (`IsJacquetAction A J`), this module evaluates
the trace of a torus element after `J` through the generalized weight spaces of the torus.
This is the form of the twisted trace in the clause `HasTwistedTraceWeights` of
`NormComparison.TwistedSphericalSeparation`.

## Results

- `HasCharacterFactors.exists_eq_of_weightSpace_ne_bot`: if a representation has a finite
  filtration whose graded pieces are the characters `ψ_j`, every weight with a nonzero
  simultaneous generalized weight space (`weightSpace`, module `PrincipalSeriesWeightTrace`) is
  one of the `ψ_j`. A nonzero vector of the weight space reaches a first step of the filtration,
  its class in that graded piece is nonzero, and there the torus acts by `ψ_j`.
- `CyclicBorelAction.IsJacquetAction.mul_rho`: `J ∘ ρ(s) = ρ(σ s) ∘ J` on the Jacquet module,
  where `σ s` is the action of the generator on the torus.
- `CyclicBorelAction.IsJacquetAction.pow_degree`: `J ^ degree = 1`.
- `CyclicBorelAction.jacquetTwistCoefficient J η` is `restrictTrace J (jacquetWeightSpace V η)`,
  the trace of `J` on the generalized weight space of `η` (zero if that space is not
  invariant).
- `CyclicBorelAction.trace_rho_mul_eq_sum_fixedJacquetCharacters`: if `V` has Weyl-labelled
  Jacquet weights for the pullback `χ ∘ N` of a base character (`HasWeylWeights`), the Jacquet
  module is finite-dimensional, the torus is commutative and the generator preserves the
  half-modulus, then
  `trace (ρ(t) ∘ J) = δ^{1/2}(t) · ∑_η jacquetTwistCoefficient J η · η(t)`,
  the sum over `NormComparison.fixedJacquetCharacters χ labels` (the normalized characters of
  the labels fixed by the generator) and `E_η = jacquetWeightSpace V η`. It applies
  `trace_mul_eq_sum_weightSpace` to the weights `δ^{1/2} η`; by the first result these are the
  only weights with nonzero weight space.
- `CyclicBorelAction.exists_mapsTo_jacquetWeightSpace_of_fixed`: for a fixed character `η`, `J`
  preserves `E_η` and `jacquetTwistCoefficient J η` is the trace of the restriction.

## Provenance

The decomposition of the twisted trace on the Jacquet module along the generalized weights of
the torus, with only the weights fixed by the generator contributing, is the computation in
Labesse's proof of Proposition 7′ (Duke Math. J. 61, 1990, pp. 526–527). The statements and
proofs here are the Library's own formulation.
