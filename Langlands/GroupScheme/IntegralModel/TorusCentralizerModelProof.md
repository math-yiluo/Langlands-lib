# Reductive models of centralizers of split tori: proof

Module `Langlands.GroupScheme.IntegralModel.TorusCentralizerModelProof`. It proves
`Langlands.GroupScheme.IntegralModel.torusCentralizerModel : TorusCentralizerModelStatement.{u}`,
the proposition of the module `Langlands.GroupScheme.IntegralModel.TorusCentralizerModel`.

Over a nonarchimedean local field `F` with integers `𝒪`: let `𝒟` be a reductive model of `D`,
`t : T ⟶ D` a maximal torus with a reductive model `𝒯` and a model morphism `𝒯 ⟶ 𝒟` extending
`t`, and `r : R ⟶ D` a subgroup containing `T` that represents the centralizer of a split torus
`A ⟶ R`. Then `R` has a reductive model `ℛ` with a model morphism `ℛ ⟶ 𝒟` extending `r`, and
`𝒟(𝒪) ∩ R(F) = ℛ(𝒪)`. This is the remark of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §4.3, p. 143, that `K ∩ R(F)` is hyperspecial in `R(F)`.

## Proof

The proof combines two theorems:

- `torusCentralizerModel_of_torusModelCocharacter` (module
  `Langlands.GroupScheme.IntegralModel.TorusCentralizerModelReduction`) derives the proposition
  from `TorusModelCocharacterStatement`. The model `ℛ` is the dynamic centralizer in `𝒟` of an
  integral cocharacter extending a cocharacter `ν` of `A` with the same centralizer as `A`; its
  fibres are connected reductive as centralizers of cocharacters of connected reductive groups,
  and its integral points are compared with those of `𝒟` through the closed inclusion `ℛ ⟶ 𝒟`.
  The Markdown of that module gives the steps.
- `torusModelCocharacter` (module `Langlands.GroupScheme.IntegralModel.TorusCocharacterProof`)
  proves `TorusModelCocharacterStatement`: every cocharacter of the generic fibre of a model
  whose group is a torus over `𝒪` extends to a cocharacter of the model over `𝒪`.
