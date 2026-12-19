# Reducing models of Levi preimages in the simply connected cover to two model inputs

Module `Langlands.GroupScheme.IntegralModel.CoverLeviModelReductionStatement`. It states one
proposition, `Langlands.GroupScheme.CoverLeviModelReductionStatement`, and does not prove it.

## Statement

`CoverLeviModelReductionStatement` is the implication

```
SimplyConnectedCoverModelStatement → TorusCentralizerTorusModelStatement →
  CoverLeviModelStatement
```

of three propositions in the same universe `u`:

- `SimplyConnectedCoverModelStatement` (module
  `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModel`): for a reductive model `𝒟`
  over `𝒪[F]` of a connected reductive group `D` over a nonarchimedean local field `F`, with a
  maximal torus `T` having a reductive model `𝒯 ⟶ 𝒟`, the simply connected cover `D_sc` of the
  derived group has a reductive model `𝒮 ⟶ 𝒟` whose integral points are the preimage of
  `𝒟(𝒪)`, and a maximal torus over `T` with a reductive model mapping to `𝒮`;
- `TorusCentralizerTorusModelStatement` (module
  `Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModel`): in the same setting, the
  centralizer `R = Z_D(A)` of a split torus, containing `T`, has a reductive model `ℛ ⟶ 𝒟`
  with `ℛ(𝒪) = R(F) ∩ 𝒟(𝒪)` to which `𝒯` maps;
- `CoverLeviModelStatement` (module `Langlands.GroupScheme.IntegralModel.CoverLeviModel`): for
  Levi subgroups `T ⊆ R ⊆ L` of `D`, given as centralizers of split tori, the preimages
  `R_sc ⊆ L_sc` in `D_sc` have reductive models `ℛ ⟶ ℒ` with `ℒ(𝒪)` the preimage of `𝒟(𝒪)`
  and `ℛ(𝒪) = R_sc(F) ∩ ℒ(𝒪)`.

## Origin

All three propositions put into the language of models remarks from Waldspurger, *À propos
du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §§4.3–4.4, pp. 143–146; their
Markdown pages quote them. The implication itself is not in the source. It holds because the
preimage in `D_sc` of the centralizer of a split torus is the centralizer of a cocharacter of
`D_sc`. So `TorusCentralizerTorusModelStatement` can be applied inside the model of `D_sc` given
by `SimplyConnectedCoverModelStatement`, first to `L_sc` and then, inside the model of `L_sc`,
to `R_sc`.
