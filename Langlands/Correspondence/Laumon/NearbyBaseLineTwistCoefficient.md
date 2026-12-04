# Twisting nearby cycles by a base complex: coefficient change

Module `Langlands.Correspondence.Laumon.NearbyBaseLineTwistCoefficient`. The theorem
`Langlands.Henniart.Laumon.isNearbyBaseLineTwistCoefficient` proves
`IsNearbyBaseLineTwistCoefficient f a W₀ hW hW' B` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`) for every chart
`f : X ⟶ Spec (endRing k)` over the end trait, morphism `a : Λ ⟶ Λ'` of commutative condensed
rings, complex `W₀` on `Spec k` such that the pullbacks `W` of `W₀` and `W'` of `T_a W₀` to the
strict chart are dualizable (proofs `hW`, `hW'`), and complex `B` on `X`.

## The statement

Notation as in `NearbyBaseLineTwistLemmas`, with `Ψ`, `Ψ'` the nearby cycles for `Λ`, `Λ'`,
`I = Li^*`, `I' = Li^*` with coefficients `Λ'`, `T_a` the derived extension of scalars
`L(Mod.extendScalars (coefficientMap a _))` on each scheme, and `θ`, `θ'` the twists
`nearbyBaseLineTwist` for `(B, W₀)` and for `(T_a B, T_a W₀)`. The equation is

    T_a(θ.hom) ≫ m ≫ (ncm_B ⊗ sbci.hom) = ncm_{B ⊗ W₀|_X} ≫ Ψ'(Lp^*(bici.hom)) ≫ θ'.hom

where `m` is the tensor comparison `derivedExtendScalarsTensorIso` of `T_a` on the special
fibre, `ncm = nearbyCyclesCoefficientMap`, `sbci = specialBaseLineCoefficientIso f a W₀ :
T_a I W ≅ I' W'` and `bici = baseLineInputCoefficientIso f a W₀ B :
T_a(B ⊗ W₀|_X) ≅ T_a B ⊗ (T_a W₀)|_X`.

## The proof

The equation is `nearbyBaseLineTwist_coefficient_core` (module `NearbyBaseLineTwistLemmas`)
with `TS`, `Tx` the extensions of scalars on the special fibre and on the strict chart and
`P' = Lp^*` with coefficients `Λ'`, and the hypotheses

- the definitions of `θ`, `θ'` and of the inverses of the twists
  `M.nearbyCyclesTwistIso` (by `rfl`), and `sp = M.twistSpecializationMap Λ (Iso.refl _)` for
  `W` and `W'` (`chartSpecialization_eq_twistSpecializationMap`);
- `ncm_K = chartNearbyCyclesCoefficientMap f a K^nr ≫ Ψ'(P_K)` for `K = B` and
  `K = B ⊗ W₀|_X`, where `P = (derivedUpperStarExtendScalarsIso a p).hom`
  (the equation lemma `nearbyCyclesCoefficientMap.eq_1`);
- the definitions of `specialBaseLineCoefficientIso`, `baseLineInputCoefficientIso` and
  `strictBaseLineCoefficientIso`;
- `τ.hom = δ_{Lp^*}` for `Λ` and `Λ'` (`strictBaseLineTensorIso_hom`);
- the naturality of `chartNearbyCyclesCoefficientMap` at `τ.hom`
  (`chartNearbyCyclesCoefficientMap_naturality`);
- the compatibility of the lax tensor map of nearby cycles with extension of scalars,
  weil-conjectures's `NearbyCyclesModel.extendScalars_map_tensorMap`, together with
  `extendScalarsComparison_traitNearbyModel`, which identifies its comparison
  `NearbyCyclesModel.extendScalarsComparison` with `chartNearbyCyclesCoefficientMap`;
- the naturality of the tensor comparison of `T_a` (`derivedExtendScalarsTensorIso_natural`)
  and of the lax tensor map of nearby cycles for `Λ'` (`NearbyCyclesModel.tensorMap_natural`),
  both from weil-conjectures;
- the naturality of specialization for `Λ'` (`chartSpecialization_naturality`) and its
  compatibility with extension of scalars (`chartSpecialization_extendScalars`);
- the compatibility of `P` with the lax tensor maps of `Lp^*` (weil-conjectures's
  `extendScalars_tensorHom_comp_μ_leftDerivedUpperStar`), the relations `δ ≫ μ = 𝟙` and
  `μ ≫ δ = 𝟙` of the monoidal functors `Lp^*` (`Functor.Monoidal.δ_μ`, `Functor.Monoidal.μ_δ`),
  and the naturality of `δ` on the right (`Functor.OplaxMonoidal.δ_natural_right`);
- `P_B ⊗ s = (P_B ⊗ P_{W₀|_X}) ≫ (Lp^*(T_a B) ◁ Lp^*(ζ.hom))` for
  `s = (strictBaseLineCoefficientIso f a W₀).hom = P_{W₀|_X} ≫ Lp^*(ζ.hom)`, with
  `ζ = chartBaseLineCoefficientIso f a W₀` (`tensorHom_eq_tensorHom_comp_of_whiskerLeft_aux`).

## How the core theorem is applied

As in `NearbyBaseLineTwistSquares`, the hypotheses are stated with `have`, reverted into the
goal, the large terms are replaced by variables with `generalize_unchecked` (module
`Langlands.Tactic.GeneralizeUnchecked`), and the core theorem is applied to the variables. The
module adds local tactics:

- `replace_term` replaces, in the goal, the extension of scalars on the total space of the trait
  model by the same functor written on `strictChart`, the two spellings of that scheme;
- `unfold_all_comp_obj` rewrites the objects `(F ⋙ G).obj K` to `G.obj (F.obj K)`;
- `id_wrap` replaces the goal `G` by a new goal `G` and closes the old one by `@id G _`, so that
  an application `p e` of a later abstraction `p` stays in the proof term;
- `exact_unchecked e` closes the goal with `e` and `rfl_unchecked` closes an equation
  `a = b` with `Eq.refl a`, without the elaborator's comparison of the types.

The weil-conjectures lemmas and the statement's definitions name the monoidal structures of the
derived categories, the sheafification and the Grothendieck abelian structures of the module
categories, and the coefficient monoids by different instance terms
(`Mod.derivedMonoidalCategory` and `ModuleRingedComparison.compactInternalDerivedMonoidal`,
for instance), which agree only after unfolding. The elaborator's unification of these terms
takes up to several minutes for a single hypothesis of the core theorem, while the kernel
compares them quickly. The proof therefore applies the core theorem with `refine` and closes
each of its hypotheses with `exact_unchecked`; it also proves the definitional facts about the
inverses of the two twists with `rfl_unchecked`, and the `hom` components of the three
coefficient isomorphisms with `exact_unchecked`. The kernel checks the whole proof term, so a
hypothesis whose type did not agree with the core theorem's would make the theorem fail to
compile.

## Imports

The module imports `Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas` and makes the
same instance changes as that module.
