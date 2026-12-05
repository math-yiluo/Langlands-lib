# Tensoring tame local Fourier inputs by a line from the constants

## Statement

`LocalTameFourierBaseLineTensorReductionStatement` is the implication
`LocalFourierBaseLineTensorStatement → TameLocalFourierBaseLineTensorStatement`.
`localTameFourierBaseLineTensor` proves it.

The premise `LocalFourierBaseLineTensorStatement` (module
`LocalFourierBaseChange`) is the compatibility of the local Fourier
transforms with tensoring by the unramified line `unramifiedLine k ℓ χ`
of an unramified `ℓ`-adic character `χ` of the absolute Galois group of
`LaurentSeries k`. It provides a compatible local Fourier system, a
natural identification `κ` of local kernels and `IsChartUnramifiedTwist`
at the closed pair. The induced map of degree-one stalks from
`F(V ⊗ L)` to `F(V)` is an isomorphism, and it multiplies the action of
each `σ'` by `χ σ'`. This all-phase comparison is a hypothesis of the
implication proved here. For a rank-one tame input in the phase
`(0,∞')`, it is the formula used by Laumon (1987) in (3.5.3.1),
printed p. 198: the local transform of `V ⊗ W`, for `W` unramified of
rank one, is the local transform of `V` tensored with the unramified
rank-one module on the target attached to the same Galois module of the
constants, that is, with the same unramified character.

The conclusion `TameLocalFourierBaseLineTensorStatement` (module
`LocalTameFourierLineReduction`) concerns a finite field `k`, a prime
`ℓ` different from its characteristic, a nontrivial additive character
`ψ`, a phase `φ`, any compatible local Fourier system `S`, a lisse sheaf
`V` on the punctured end at `0` and a lisse sheaf `U` on `Spec k` whose
monodromy representation on the constants has `Module.finrank` one. If
`V` has `HasTameLocalFourierStalk` (finite degree-one stalk of rank
`tameFourierRank φ` of the input rank, with trivial action of end wild
inertia), then so does `fieldLisseTensor ℓ V U'`, where `U'` is the
pullback of `U` along `puncturedEndToBase k .zero`.

## Supporting results

- `finite_finrank_of_iso`: a module isomorphic to a finite module is
  finite of the same `Module.finrank`.
- `eq_id_of_twisted_comm`: let `α : M ⟶ N` and `β : N ⟶ P` be
  isomorphisms of modules, `α` intertwining `a` with `b`, and `β`
  satisfying `β (b v) = s • c (β v)` with `s = 1`. If `c` is the
  identity, then `a` is the identity.
- `localFourierInputTensorBaseIso`: the local Fourier input of
  `fieldLisseTensor ℓ V U'` is isomorphic to the tensor product of the
  input of `V` with the derived pullback of the complex of `U` along
  `puncturedEndToBase k .zero`. It composes the comparison of the
  ordinary tensor bifunctor (`ordinaryTensorBifunctorIso`), the
  comparison of tensor products under the equivalence of adic sheaves
  with condensed modules (`adicSheafEquivCondensedModTensorIso`), the
  tensor product of single complexes for the locally free `V`
  (`singleFunctorTensorObjIso`) and the identification of the derived
  pullback of a single complex
  (`adicUpperStarCompCondensedModIso`, `mapDerivedCategorySingleFunctor`,
  `leftDerivedUpperStarIsoMapDerivedCategory`).
- `endLisseRank_unramifiedTensor`: tensoring with the pullback of
  `unramifiedLine k ℓ χ` preserves `endLisseRank`. The monodromy of a
  tensor product is the tensor product of the monodromies
  (`fieldMonodromyTensorEquiv`), and the pullback of the line has rank
  one by `rank_endCompletionLisseFunctor_obj` and
  `completedUnramifiedLine_rank_monodromy`.
- `unramifiedCharacter_eq_one_of_mem_wild`: an unramified character
  takes the value one on local wild inertia, since local wild inertia
  lies in absolute inertia (`localWildInertia_le_absoluteInertia`).
- `hasTameLocalFourierStalk_unramifiedTensor`: the conclusion for `U`
  equal to `unramifiedLine k ℓ χ`, assuming the premise.

## Proof

For `hasTameLocalFourierStalk_unramifiedTensor`, the premise applied to
`χ` gives a system `S₀`, for the phase `φ` an identification `κ`, a
trivialization `t` of the line on the strict chart and the two clauses
of `IsChartUnramifiedTwist` for `V`. Let `g` be
`localFourierInputTensorBaseIso` for `V` and the line. The stalk map
`α = localFourierStalkMap ℓ ψ φ S₀ g.hom` is an isomorphism
(`isIso_localFourierStalkMap`). Let `β` be the degree-one cohomology of
the map of stalk complexes from `IsChartUnramifiedTwist`. It is an
isomorphism, being the image of an isomorphism. By
`finite_finrank_of_iso` applied to `α ≪≫ β`, the stalk of the tensor
product is finite of the same rank as the stalk of `V`. That rank is
`tameFourierRank φ` of the input rank of `V`, which equals the input
rank of the tensor product by `endLisseRank_unramifiedTensor`.

Let `σ` be in end wild inertia. By canonicity
(`localFourierStalkAction_eq_of_systems`), the action of `σ` for `S`
equals its action for `S₀`, so it suffices to work with `S₀`. By
`mem_map_localWildInertia_of_mem_endWildInertia`, `σ` is the
restriction `completionRestriction k τ` of an element `τ` of local wild
inertia of the completion. The map `α` intertwines the actions of `σ`
(`localFourierStalkMap_wild_equivariant`). The map `β` multiplies the
action of `σ` by the image of `χ τ` in the coefficient sections ring,
which is one by `unramifiedCharacter_eq_one_of_mem_wild`. The action of
`σ` on the stalk of `V` is the identity by hypothesis, transported to
`S₀` by canonicity. `eq_id_of_twisted_comm` gives the identity on the
stalk of the tensor product.

For `localTameFourierBaseLineTensor`, the line `U` is isomorphic to
`unramifiedLine k ℓ χ` for some unramified `χ`
(`exists_unramifiedLine_iso_of_constant_rank_one`, module
`ConstantLisseUnramifiedLine`). Pulling back and tensoring this
isomorphism with `V` gives an isomorphism of lisse sheaves
(`lisseIsoFieldLisseTensor`). The tame stalk property transfers along
it (`hasTameLocalFourierStalk_of_lisseIso`), so the result follows from
`hasTameLocalFourierStalk_unramifiedTensor`.
