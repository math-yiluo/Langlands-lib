# Proof of finite generation of minimal principal series

`minimalPrincipalSeriesFiniteGeneration` proves `MinimalPrincipalSeriesFiniteGenerationStatement`:
for a linear real reductive group `R` of inner type, a minimal parabolic pair `P` and the data `d`
of a principal series induced from `P`, every structure `Y : d.HarishChandraModule` (actions of `K`
and `𝔤_ℂ` on the smooth `K`-finite vectors of `d.frechetRepresentation` that are compatible with
the representation) gives a `(𝔤_ℂ, K)`-module `Y.toGKModule` that is finitely generated over
`U(𝔤_ℂ)` (`GKModule.IsFinitelyGenerated`).

This is the finite generation of the Harish-Chandra module of `I(σ, ν)` in Wallach, *Real
Reductive Groups I* (1988), obtained there from 5.3.1–5.3.4 (printed pp. 144–148), Lemma 5.4.2
(printed p. 150) and Proposition 5.5.5 (printed p. 155).

## Proof

The proof is one application of the reduction `minimalPrincipalSeriesFiniteGeneration_of_inputs`
(module `MinimalPrincipalSeriesFiniteGenerationReductionProof`), which proves
`MinimalPrincipalSeriesFiniteGenerationReductionStatement`: the three statements below imply
`MinimalPrincipalSeriesFiniteGenerationStatement`. Each of the three is proved in the Library and
supplied to the reduction:

1. `NormalizedInductionAdmissibleStatement`, proved by `normalizedInductionAdmissible` (module
   `NormalizedInductionAdmissibleProof`): normalized induction from `P` of a finite-dimensional
   representation of the zero Levi subgroup is admissible for `K`.
2. `MinimalPrincipalSeriesCyclicVectorStatement`, proved by `minimalPrincipalSeriesCyclicVector`
   (module `MinimalPrincipalSeriesCyclicVectorProof`): if `Re(ν − ρ)` lies in the open positive
   cone, the principal series has a smooth `K`-finite vector whose `G`-translates span a dense
   subspace (Wallach 1988, 5.3.1–5.3.4 and Lemma 5.4.2).
3. `MinimalPrincipalSeriesShiftStatement`, proved by `minimalPrincipalSeriesShift` (module
   `MinimalPrincipalSeriesShiftProof`): every minimal principal series is a `(𝔤_ℂ, K)`-quotient of
   a principal series with `Re(ν' − ρ)` in the open positive cone, tensored with a
   finite-dimensional module (Wallach 1988, proof of Proposition 5.5.5).

The universe parameters `u`, `v`, `w` of the theorem are those of the statements; each input is
used at the same universe parameters.
