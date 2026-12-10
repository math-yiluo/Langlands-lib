# The right regular representation on continuous functions

For a topological group `G` that is locally compact and σ-compact, this module defines the
Fréchet representation (`FrechetRepresentation`, module
`Langlands.Representation.RealReductive.Representation`)

```
rightRegularFrechet G : FrechetRepresentation.{0, 0} G
```

on `C(G, ℂ)` with the compact-open topology, `G` acting by right translation
`(R(g) f)(x) = f(x g)`. Its Harish-Chandra space contains the `K`-finite functions of a block of
`GL_n(F)`, as the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockSmoothVectors` proves.

## Declarations

- `isUniformAddGroup_continuousMap`: an instance making `C(α, β)` a uniform additive group when
  `β` is one. The uniform structure of `C(α, β)` is induced from uniform convergence on compact
  sets (`ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact`), along the additive map
  `toUniformOnFunIsCompactAddHom`, and `IsUniformInducing.isUniformAddGroup` transfers the
  property.
- `rightRegularCLM G g`: right translation by `g` as a continuous linear map, continuous by
  `ContinuousMap.continuous_precomp`; `rightRegularCLM_apply` is the formula `f (x * g)`.
- `rightRegularHom G : G →* (C(G, ℂ) →L[ℂ] C(G, ℂ))`.
- `continuous_rightRegular`: joint continuity of `(g, f) ↦ R(g) f`. The map
  `g ↦ (x ↦ x g)` into `C(G, G)` is continuous, and composition `C(G, G) × C(G, ℂ) → C(G, ℂ)`
  is jointly continuous for locally compact `G` (`ContinuousMap.continuous_comp'`).
- `restrictScalars_continuousMap_eq`: the real module structure obtained by restricting scalars
  from `ℂ` is the pointwise real module structure of `C(G, ℂ)`, so Mathlib's local convexity
  of `C(G, ℂ)` applies.
- `rightRegularFrechet G`. Completeness, metrizability (first countability) and the Hausdorff
  property of `C(G, ℂ)` come from Mathlib instances for locally compact, σ-compact `G`
  (`Mathlib.Topology.Metrizable.ContinuousMap`, `Mathlib.Topology.ContinuousMap.LocallyConvex`).
