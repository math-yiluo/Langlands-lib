# Tensor factorization of a jointly irreducible space with a smooth finite action

Lean module: `Langlands.Automorphic.PlaceComponentFiniteActionFactorization`.

This module is abstract. It splits off an irreducible admissible `(𝔤, K)`-factor `W` from a
space `M` that is irreducible under a compact group `K`, a Lie algebra `𝔤` and a topological
group `G` acting together. The complementary factor is an irreducible admissible
representation of `G`.

## Setting

In the namespace `Langlands.Automorphic.PlaceComponent`, fix the following:

* a compact topological group `K` (`[IsTopologicalGroup K] [CompactSpace K]`);
* a complex Lie algebra `𝔤` and a topological group `G`;
* a complex vector space `V` (in `Type u`);
* a representation `κ : Representation ℂ K V`, a Lie action `π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V` and a
  representation `σ : Representation ℂ G V`;
* a subspace `M` of `V`.

The theorems below use the following hypotheses:

* `hfin : IsLocallyFinite κ` and `hweak : IsWeaklyContinuous κ`
  (`Langlands.Automorphic.PlaceComponentDetection`);
* `hM0 : M ≠ ⊥`;
* `hMs : IsStable κ π M`, and `hMf`: `σ(g)` maps `M` into itself;
* `hσκ`, `hσπ`: each `σ(g)` commutes with every `κ(k)` and every `π(X)`;
* `hirr`: every subspace `N ≤ M` that is stable under `κ`, `π` and `σ` is `⊥` or `M`;
* `hsm`: every vector of `M` is smooth for `σ` (`Langlands.IsSmoothVector`), that is, fixed
  by some open subgroup of `G`;
* `hadm`: for every open subgroup `H` of `G`, the subspace `levelPart σ M H` is admissible for
  `κ` (`IsAdmissible κ`: every continuous finite-dimensional matrix representation of `K`
  occurs in it with finite multiplicity).

## Results

* `levelPart σ M H` is `M ⊓ fixedVectors σ H`, the vectors of `M` fixed by the subgroup `H`
  (`mem_levelPart`).
* `exists_isIrreducible_isAdmissible_of_finiteAction`: under the hypotheses above, `M`
  contains a subspace `W` with `IsIrreducible κ π W` and `IsAdmissible κ W`.
* `exists_tensorFactorization_of_finiteAction`: under the same hypotheses there are
  - a subspace `W ≤ M` with `hW : IsIrreducible κ π W` and `IsAdmissible κ W`;
  - a nonzero complex vector space `Y` (in the universe `u` of `V`) with a representation
    `τ` of `G` that is irreducible (`τ.IsIrreducible`) and admissible
    (`Langlands.IsAdmissible τ`);
  - an injective linear map `Ξ : W ⊗ Y → V` with range `M`, such that
    `Ξ ∘ (κ(k)|_W ⊗ 1) = κ(k) ∘ Ξ`, `Ξ ∘ (π(X)|_W ⊗ 1) = π(X) ∘ Ξ` and
    `Ξ ∘ (1 ⊗ τ(g)) = σ(g) ∘ Ξ`.

  Here `κ(k)|_W` and `π(X)|_W` are `restrictCompact hW.2.1 k` and `restrictLie hW.2.1 X`.

## Proof

*An irreducible admissible submodule.* Pick a nonzero `x₀ ∈ M` and an open subgroup `H` of `G`
fixing it. `exists_not_mem_freeSet` gives a continuous matrix representation `τ` of `K` such
that `x₀` is not `τ`-free, that is, `x₀ ∉ freeSet π hfin hweak τ`. The `τ`-free vectors of `M`
form a subspace. It is stable under `κ` and `π`, and also under `σ` (`freeSet_map`), because
`σ` commutes with `κ` and `π`. This subspace misses `x₀`, so by `hirr` it is `⊥`. Hence every
nonzero stable subspace of the level part `M_H = levelPart σ M H.toSubgroup` has a nonzero
`τ`-intertwiner. `M_H` is stable under `κ` and `π`, because `σ` commutes with both. It is
nonzero, since it contains `x₀`, and it is admissible by `hadm`. The Library theorem
`exists_isIrreducible_isAdmissible` (`Langlands.Automorphic.CuspidalArchimedeanPlaceComponent`)
then gives an irreducible admissible `W ≤ M_H ≤ M`.

*Tensor factorization.* This part follows the abstract part of
`Langlands.Shimura.Unitary.SimilitudeAutomorphicFactorization`. `Y` is the multiplicity space
`multiplicity hW hMs` of simultaneous `(𝔤, K)`-maps `W → M`, with the additive group
`GKTensorEvaluation.gkTensorMultiplicityGroup`. `τ` is `multiplicityAction`, composition with
`σ(g)`. `Ξ` is `tensorEvaluation`, `w ⊗ f ↦ f(w)`.

* The restricted pair `(κ|_W, π|_W)` satisfies `GKModuleDensity.Hyp`. Irreducibility and
  admissibility come from `isIrreducibleGKModule_restrict` and
  `isAdmissibleGKModule_restrict`. Local finiteness pulls back the finite-dimensional
  `κ`-stable subspaces given by `hfin`. Weak continuity extends a linear form on `W` to `V`
  (`LinearMap.exists_extend`) and applies `hweak`. Hence `Ξ` is injective
  (`tensorEvaluation_injective`).
* `Y` is nonzero, because it contains the inclusion `W → M` (`nontrivial_multiplicity`).
* The range of `Ξ` lies in `M` (`tensorEvaluation_mem`), and `Ξ` intertwines the three
  actions (`tensorEvaluation_compact`, `tensorEvaluation_lie`, `tensorEvaluation_finite`).
* `range_eq_and_irreducible_of_tensor` (`Langlands.Automorphic.ArchimedeanFiniteTensorFactors`)
  uses `hirr` to show that the range is all of `M` and that `τ` is irreducible.
* `admissible_of_tensor` (same module) shows that `τ` is admissible. It uses `hsm`, `hadm`,
  the `K`-finiteness of every vector of `W` (`FiniteVectors.isFiniteVector_of_mem`) and the
  weak continuity of `κ|_W`.
