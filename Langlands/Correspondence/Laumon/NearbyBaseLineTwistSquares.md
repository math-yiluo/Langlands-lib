# Twisting nearby cycles by a base complex: specialization and arithmetic action

Module `Langlands.Correspondence.Laumon.NearbyBaseLineTwistSquares`. The theorem
`Langlands.Henniart.Laumon.isNearbyBaseLineTwist` proves `IsNearbyBaseLineTwist f Λ W₀ hW B`
(module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`) for every chart
`f : X ⟶ Spec (endRing k)` over the end trait, commutative condensed ring `Λ`, complex `W₀` on
`Spec k` with dualizable pullback `W` to the strict chart (proof `hW`), and complex `B` on `X`.

Notation as in `NearbyBaseLineTwistLemmas`: `M = traitNearbyModel (endStrictRingHom k) f`,
`Ψ = M.nearbyCycles Λ`, `I = Li^*` for the special fibre `i = M.i`, `p` the projection of the
strict chart, `B^nr = Lp^* B`, `τ = strictBaseLineTensorIso f Λ W₀ B :
(B ⊗ W₀|_X)^nr ≅ B^nr ⊗ W`, and `θ = nearbyBaseLineTwist f Λ W₀ hW B`, which is by definition
`Ψ(τ) ≪≫ tw` for `tw = M.nearbyCyclesTwistIso Λ hW (Iso.refl _) B^nr`, whose inverse is by
definition `Ψ(B^nr) ◁ σ ≫ M.tensorMap Λ B^nr W` with `σ = M.twistSpecializationMap Λ (Iso.refl _)`.

## Specialization

The first clause, `sp_{B ⊗ W₀|_X} ≫ θ.hom = I(τ) ≫ (μIso I)⁻¹ ≫ (sp_B ▷ I W)`, is
`nearbyBaseLineTwist_specialization_core` with the hypotheses

- the naturality of specialization at `τ.hom` (`chartSpecialization_naturality`);
- `sp_W = σ` (`chartSpecialization_eq_twistSpecializationMap`);
- `μ_I(B^nr, W) ≫ sp_{B^nr ⊗ W} = (sp_{B^nr} ⊗ sp_W) ≫ M.tensorMap Λ B^nr W`
  (`μ_comp_chartSpecialization_tensor`);
- the definitions of `θ` and of `tw⁻¹`, and `nearbySpecialization Λ f B =
  chartSpecialization Λ f B^nr` (all by `rfl`), and `(μIso I).hom = μ_I`.

## Arithmetic action

For `σ` in the Galois group, the second clause is `nearbyBaseLineTwist_action_core` with
`G = L(g_σ^*)` (pullback along `strictChartGalois f σ _`), `S = L(s_σ^*)` (pullback along
`strictChartSpecialGalois f σ _`), `ex` the pullback exchange of the morphism of models
`traitNearbyModelGalois f σ _`, `c` the inverse of the composition isomorphism
`leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ _)`, and the hypotheses

- the naturality of `ex` at `τ.hom`;
- the monoidality of the pullback exchange, weil-conjectures's
  `NearbyCyclesModel.Hom.map_tensorMap_comp_pullbackExchange_app`;
- the naturality of `M.tensorMap` (`NearbyCyclesModel.tensorMap_natural`) at the components of
  `c` at `B` and `W₀|_X`;
- the monoidality of `c` (`map_δ_comp_δ_comp_compOfEq_inv`), with `τ.hom = δ_{Lp^*}`
  (`strictBaseLineTensorIso_hom`);
- `(μIso S)⁻¹ = δ_S` and the naturality of `δ_S` on the right;
- the compatibility of specialization of `W₀|_X` with the arithmetic actions, the Library's
  `nearbySpecialization_nearbyCyclesAction`;
- the descriptions `nearbyCyclesAction_eq_comp` (for `B`, `W₀|_X` and `B ⊗ W₀|_X`) and
  `specialFibreAction_eq_comp` (for `W₀|_X`) of the actions, and the definitions of `θ` and
  `tw⁻¹`.

## How the core theorems are applied

Lemma by lemma, the hypotheses above are the hypotheses of the core theorems with concrete
terms in place of the variables, but they are elaborated in different contexts: the
weil-conjectures lemmas name the monoidal structures and categories of the derived categories by
other instance terms than the statement's definitions, and the composite functors and the
strict chart occur in several definitionally equal forms. Matching the concrete terms directly
makes Lean unfold derived functors and comparison isomorphisms, which does not finish in
reasonable time. The proof therefore

1. states the hypotheses with `have` and reverts them into the goal;
2. replaces the large terms of the goal (the twist, the actions, the comparisons, the tensor
   maps, the specialization maps, and then the functors `Ψ`, `I`, `S`, `G`) by variables, with
   `generalize_unchecked` (module `Langlands.Tactic.GeneralizeUnchecked`), which matches
   occurrences up to instances and leaves the type check of the abstracted goal to the kernel;
3. closes the goal with `id (fun … => core …)`, so that the kernel checks the application of
   the core theorem with these terms as variables.

In the action clause, two local tactics help with step 2. `generalize_by_arg` abstracts the
pullback functor `G`, which occurs in three definitionally equal spellings (differing in
instance terms and in the name of the strict chart), by matching every left derived pullback
along a morphism with the head constant of the Galois automorphism and checking that it is
definitionally equal to `G`. `unfold_comp_obj G` rewrites
the objects `(F ⋙ G).obj K` to `G.obj (F.obj K)`. The comparison
`pullbackSquareComparison Λ (traitNearbyModelGalois f σ _).commSq_i` is abstracted before its
component at `W`, since the kernel otherwise unfolds it when comparing the two spellings of that
component.

## Imports

The module imports `Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas` and makes the
same instance changes as that module.
