# Good-reduction unramifiedness of the λ-adic cohomology of a Harris CM level

The module `Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedProof`
proves the proposition `CMHarrisKottwitzGoodReductionUnramifiedStatement` of
`Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs`:

```
theorem cmHarrisKottwitzGoodReductionUnramified :
  CMHarrisKottwitzGoodReductionUnramifiedStatement.{wS, wR} D C … q ρ existence geometry hRigid U
```

for all the parameters of that proposition: the central simple unitary data `D`, the
signature charts `C`, the fourteen input hypotheses from `preservation` to `htor`, the
representability `q`, the algebraic representation `ρ` on the `K`-vector space `W`, the
dual-scheme inputs `existence` and `geometry`, the rigidity `hRigid` at every small level,
and the small level `U`. The universe parameters
`wS` and `wR` are those of the derived-category instances in the statement, and the
theorem holds for both of them arbitrary.

Under the division hypothesis `∀ a : A, a ≠ 0 → IsUnit a` and the hypothesis `3 ≤ n` or
a second chart index, the theorem gives a finite set `S₀` of finite places of `ℚ` such
that for every `p ∉ S₀`, every place `v` of `F` above `p`, every finite place `ℓ ≠ p` of
`ℚ`, every place `λ` of `K` above `ℓ` and every degree `i`, the inertia group at `v` acts
trivially on `H^i(S_U ×_F F̄, W)_λ` (`CMHarrisLambdaCohomologyUnramifiedAt`). The set
`S₀` does not depend on `ℓ`, `λ` or `i`.

## Proof

The theorem is a single application of
`cmHarrisKottwitzGoodReductionUnramified_of_models`
(module `Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedReduction`) to two
theorems of the Library:

1. `cmHarrisGoodReductionModels D C … q ρ existence geometry hRigid U` (module
   `Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModelsModel`) proves
   `CMHarrisGoodReductionModelsStatement` for the same parameters. Outside a finite set
   `S₀` of rational places, for every place `v` of `F` above `p ∉ S₀`, every `ℓ ≠ p` and
   every torsion stage `r`, it gives a smooth proper model `𝒳` of `S_U` over `O_(v)` and a
   finite locally constant sheaf on `𝒳`, killed by a natural number outside `v`, whose
   restriction to `S_U` is the `r`-th stage of Harris's coefficient system.
2. `smoothProperModelInertia.{wS, wR}` (module
   `Langlands.Cohomology.EtaleSmoothProperInertia.Proof`) proves
   `SmoothProperModelInertiaStatement.{wS, wR}`: on the cohomology of the geometric generic
   fibre of such a model, with coefficients in the restriction of such a sheaf, the
   inertia group at `v` acts trivially.

The reduction takes the set `S₀` of the first theorem. It passes from the torsion stages
to the `λ`-adic cohomology with `cmHarrisLambdaCohomologyUnramifiedAt_of_stages` and
identifies the Galois action on each torsion stage with the operator in
`SmoothProperModelInertiaStatement`; see
`HarrisTaylorCMGoodReductionUnramifiedReduction.md`. The resulting theorem uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The module sets the options `backward.isDefEq.respectTransparency false`,
`backward.isDefEq.respectTransparency.types false` and
`backward.defeqAttrib.useBackward true`, as the imported Harris modules do.

## Origin

Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §5, first paragraph, printed p. 661 (source
`kottwitz-1992-lambda-adic-simple-shimura`), extends `S_K` to a smooth projective scheme
over the localization of `O_E` at `v` and the coefficient sheaf to a smooth sheaf on it.
He states unramifiedness together with the weight, from Deligne's purity theorem. Here
unramifiedness alone is derived from the model by smooth and proper specialization,
Milne, *Étale cohomology* (1980), VI, Corollary 4.2, printed p. 230 (source
`milne-1980-etale-cohomology`). The model in the Library is built by spreading out each
connected component of `S_U` together with its representative abelian scheme, as
explained in `HarrisTaylorCMGoodReductionModelsModel.md`, rather than from Kottwitz's
integral moduli problem.
