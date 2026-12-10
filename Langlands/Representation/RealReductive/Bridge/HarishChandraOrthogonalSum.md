# Harish-Chandra spaces of orthogonal sums and of the compact picture

Module `Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum`.

Two descriptions of Harish-Chandra spaces used to compare multiplicities of `K`-types: through a
finite orthogonal decomposition of a Hilbert representation, and through the compact picture of
normalized induction, in which the action of `K` does not depend on the continuous parameter.
The content is internal to the Library.

## `K`-finite vectors

- `map_mem_kFiniteVectors_of_intertwines_subgroup`: a linear map that intertwines the actions of
  a subgroup `K` carries `K`-finite vectors to `K`-finite vectors.

## Finite orthogonal sums

Let `e k : τ k → π` (`k` in a finite type) be intertwining isometric embeddings of Hilbert
representations with pairwise orthogonal images whose sum is dense (`⨆ k, range (e k) = ⊤`).

- `orthogonalComponent e k`: the adjoint of `e k`. The lemmas `orthogonalComponent_apply_self`,
  `orthogonalComponent_apply_of_ne`, `orthogonalComponent_sum`, `exists_eq_sum_of_iSup_range_eq_top`
  and `sum_orthogonalComponent` say that the adjoints are the component maps of the orthogonal
  decomposition `π = ⊕ k, e k (τ k)`; `orthogonalComponent_intertwines`: the components
  intertwine, because the images are invariant subspaces.
- `orthogonalSumHarishChandraEquiv`: the map `v ↦ ∑ k, e k (v k)` is a linear equivalence from
  the product of the Harish-Chandra spaces of the `τ k` onto the Harish-Chandra space of `π`,
  with inverse given by the component maps. Both directions are built from restrictions of
  continuous intertwiners to Harish-Chandra spaces (`harishChandraSpaceMap`, module
  `Langlands.Representation.RealReductive.Bridge.HarishChandraTransport`).

## Admissible representations and the compact picture

- `harishChandraSpaceEquivOfCompact`: a linear equivalence between two admissible Hilbert
  representations that commutes with the maximal compact subgroup `K` restricts to a linear
  equivalence of their Harish-Chandra spaces. For admissible representations the Harish-Chandra
  space is the space of `K`-finite vectors (`harishChandraSpace_eq_kFiniteVectors`), which such
  an equivalence preserves (`map_mem_harishChandraSpace_of_compact`).
- `compactTranslation k`: left translation `f ↦ f(k⁻¹ ·)` on `L²(K, E)`.
- `ParabolicPair.coe_normalizedInduction_action_compact`: for `k ∈ K`, the operator of the
  normalized induced representation `π_{σ,ν}` at `k` is left translation by `k` in the compact
  picture, whatever the parameter `ν`.
- `ParabolicPair.normalizedInductionParameterEquiv`: the spaces of `π_{σ,ν}` and `π_{σ,ν'}` are
  the same closed subspace `normalizedInductionCompact σ` of `L²(K, E)`; the identity between
  them commutes with `K` (`normalizedInductionParameterEquiv_action_compact`).

Together with `harishChandraSpaceEquivOfCompact`, the last two items show that the
Harish-Chandra spaces of `π_{σ,ν}` for different `ν` are isomorphic as representations of `K`
when the induced representations are admissible: the `K`-types of a normalized induced
representation do not depend on the continuous parameter.
