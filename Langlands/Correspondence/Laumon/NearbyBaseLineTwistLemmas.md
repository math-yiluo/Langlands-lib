# Twisting nearby cycles on charts over the end trait by a base complex: lemmas

Module `Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas`. It holds the lemmas used by
`Langlands.Correspondence.Laumon.NearbyBaseLineTwistSquares`,
`Langlands.Correspondence.Laumon.NearbyBaseLineTwistCoefficient` and
`Langlands.Correspondence.Laumon.NearbyBaseLineTensorProof`, which prove
`NearbyBaseLineTensorStatement` (module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`).
All declarations are in the namespace `Langlands.Henniart.Laumon`.

Notation: `f : X ⟶ Spec (endRing k)` is a chart over the end trait (or, in the section `Chart`,
a chart `f : X ⟶ Spec A` with `ι : A →+* endStrictRing k`), `M = traitNearbyModel ι f` its
nearby-cycles model with total space the strict chart `X^nr`, special fibre `i`, generic fibre
`j` and `ε = j ≫ 𝟙`, `Ψ = M.nearbyCycles Λ`, `p : X^nr ⟶ X` the projection
`strictChartProjection`, `B^nr = Lp^* B`, and `W = strictBaseLine f Λ W₀` the pullback of a
complex `W₀` on `Spec k` to `X^nr`.

## Abstract identities

Identities in arbitrary categories and monoidal categories, each proved by rewriting:

- `comp_tensorHom_inv_eq_inv_comp_aux`: for isomorphisms `e`, `eA`, `eB`, if
  `d ≫ (eA ⊗ eB) = e ≫ d₁ ≫ d₂` then `d₁ ≫ d₂ ≫ (eA⁻¹ ⊗ eB⁻¹) = e⁻¹ ≫ d`.
- `map_eq_map_comp_map_of_eq_id_aux`: `I(u) = I(u ≫ R(e))` when `e = 𝟙`.
- `comp_eq_of_eq_of_comp_eq_aux`: `m ≫ s = r` from `s = s'` and `m ≫ s' = r`.
- `μIso_symm_trans_refl_tensor_trans_μIso_inv_aux`: for a monoidal functor `F`, the inverse of
  `μIso⁻¹ ≪≫ (𝟙 ⊗ 𝟙) ≪≫ μIso` is the identity.
- `tensorHom_eq_tensorHom_comp_of_whiskerLeft_aux`: `f ⊗ s = (f ⊗ g) ≫ w` when `s = g ≫ h`
  and `w = A' ◁ h`.

## The three squares with variables

Each core theorem states one square of the statement in arbitrary categories, with every
functor, object and morphism a variable and every needed identity a hypothesis.

`nearbyBaseLineTwist_specialization_core`. Functors `Ψ, I : C ⥤ D` (nearby cycles and `Li^*`),
an isomorphism `τ : Y₀ ≅ AW` (the identification `(B ⊗ W₀|_X)^nr ≅ B^nr ⊗ W`), isomorphisms
`tw : Ψ AW ≅ Ψ A ⊗ I W` and `θ = Ψ(τ) ≪≫ tw`, specialization maps `sp`, a map
`σ : I W ⟶ Ψ W` with `tw⁻¹ = Ψ A ◁ σ ≫ tm`, and `e : I A ⊗ I W ≅ I AW` with `e.hom = m`.
From the naturality of specialization at `τ`, the compatibility
`m ≫ sp_AW = (sp_A ⊗ sp_W) ≫ tm` and `sp_W = σ` it concludes
`sp_{Y₀} ≫ θ.hom = I(τ) ≫ e⁻¹ ≫ (sp_A ▷ I W)`. After composing with `tw⁻¹` both sides reduce
to `I(τ) ≫ sp_AW`, by `(sp_A ▷ I W) ≫ (Ψ A ◁ sp_W) = sp_A ⊗ sp_W`.

`nearbyBaseLineTwist_action_core`. In addition a functor `G : C ⥤ C` (pullback along the Galois
automorphism of the strict chart), `S : D ⥤ D` (pullback along that of the special fibre), the
exchange `ex : Ψ ⋙ S ⟶ G ⋙ Ψ`, the actions `a_K = ex_K ≫ Ψ(c_K)` on nearby cycles with
`c_K : G K ⟶ K`, and the action `a_W = q ≫ I(c_W)` on `I W`. The hypotheses are the naturality
of `ex` at `τ`, the monoidality of `ex` (`S(tm) ≫ ex_AW ≫ Ψ(δ_G) = δ_S ≫ (ex_A ⊗ ex_W) ≫ tm_G`),
the naturality of `tm` at `(c_A, c_W)`, the monoidality `G(τ) ≫ δ_G ≫ (c_A ⊗ c_W) = c_Y ≫ τ` of
`c`, the naturality of the oplax tensor map `δ_S` of `S`, and the compatibility
`S(sp_W) ≫ a^Ψ_W = q ≫ I(c_W) ≫ sp_W` of specialization of `W` with the actions. The
conclusion is `S(θ) ≫ eS⁻¹ ≫ (a_A ⊗ a_W) = a_Y ≫ θ`. The proof composes with `tw⁻¹` and
combines these squares.

`nearbyBaseLineTwist_coefficient_core`. Two copies of the data, for coefficients `Λ` and `Λ'`
(`Ψ, I : C ⥤ D` and `Ψ', I' : C' ⥤ D'`, twists `tw`, `θ` and `tw'`, `θ'`, specializations `sp`
and `sp'`, lax tensor maps `tm : Ψ A ⊗ Ψ W ⟶ Ψ AW` of `Ψ` and `tm' : Ψ' A' ⊗ Ψ' W' ⟶ Ψ' AW'`
of `Ψ'`), the extensions of scalars `TS : D ⥤ D'` (special fibre) and `Tx : C ⥤ C'` (strict
chart), the pullback `P'` with coefficients `Λ'`, and the coefficient comparisons. The maps
compared are:

- `ΦA`, `ΦW`, `ΦAW`: the comparisons `TS(Ψ K) ⟶ Ψ'(Tx K)` of nearby cycles on the strict chart
  at `K = A, W, AW`, equal to the comparisons `cmA`, `cmW`, `cmAW` (and `cmY` at `Y₀`);
- `mx : Tx AW ⟶ TAW`: the tensor comparison of `Tx` at `(A, W)`, on the strict chart with
  coefficients `Λ'`;
- `mS₂ : TS(Ψ A ⊗ Ψ W) ⟶ TS(Ψ A) ⊗ TS(Ψ W)` and `mS : TS(Ψ A ⊗ I W) ⟶ TS(Ψ A) ⊗ TS(I W)`: the
  tensor comparisons of `TS` on the special fibre at `(Ψ A, Ψ W)` and at `(Ψ A, I W)`;
- `tmT : Ψ'(Tx A) ⊗ Ψ'(Tx W) ⟶ Ψ'(TAW)`: the lax tensor map of `Ψ'` at `(Tx A, Tx W)`.

The hypotheses are: the definitions of the twists `θ`, `θ'` and of their inverses; the
description `ncm = cm ≫ Ψ'(P)` of the comparison `nearbyCyclesCoefficientMap` of nearby cycles of
a complex on `X` through the comparison `cm` on the strict chart and the pullback comparison
`P : Tx Lp^* ⟶ Lp^* T_a`; the naturality of `cmY`, `cmAW` at `τ`; the compatibility of the lax
tensor maps of nearby cycles with extension of scalars,
`TS(tm) ≫ ΦAW ≫ Ψ'(mx) = mS₂ ≫ (ΦA ⊗ ΦW) ≫ tmT`; the naturality of the tensor comparison of `TS`
in its second variable, `TS(𝟙 ⊗ tsp) ≫ mS₂ = mS ≫ (TS(𝟙) ⊗ TS(tsp))`, where
`tw⁻¹ = Ψ A ◁ tsp ≫ tm` and `tsp = sp_W`; the naturality of the lax tensor map of `Ψ'`, relating
`tmT` and `tm'`; the naturality of specialization for `Λ'`; the compatibility
`TS(sp_W) ≫ cmW = PiW ≫ sp'_{Tx W}` of specialization with extension of scalars, where
`PiW : TS(I W) ⟶ I'(Tx W)` is the comparison of `Li^*` with extension of scalars; the
compatibility of `P` with the lax tensor maps of `Lp^*`; the inverse relations between the
lax and oplax tensor maps of `Lp^*` and the naturality of the oplax one; and the definitions of
the coefficient isomorphisms. The conclusion is the equation of
`IsNearbyBaseLineTwistCoefficient` with the large terms replaced by variables. The proof
composes with `tw'⁻¹` and combines these squares.

## Specialization on the chart

- `chartSpecialization_eq_twistSpecializationMap_of_inv`,
  `chartSpecialization_eq_twistSpecializationMap`: `chartSpecialization Λ f K` is
  `M.twistSpecializationMap Λ e` for every `e : Lε^* K ≅ Lj^* K` with `e⁻¹ = 𝟙`, in particular
  for `e = Iso.refl _` (on the trait model `ε` and `j` are definitionally equal). The proof uses
  the Library's `chartSpecialization_eq`.
- `μ_comp_chartSpecialization_tensor`: `μ_{Li^*}(K, K') ≫ sp_{K ⊗ K'} =
  (sp_K ⊗ sp_{K'}) ≫ M.tensorMap Λ K K'`, from the Library's
  `tensorMap_twistSpecializationMap` with identity identifications.
- `map_δ_comp_δ_comp_compOfEq_inv`: for `g : Y ⟶ Z`, `p : Z ⟶ W` and `h : g ≫ p = gp`, the
  composition isomorphism `c = leftDerivedUpperStarCompOfEq Λ h : L(gp)^* ≅ Lp^* ⋙ Lg^*` is
  compatible with the oplax tensor maps: for complexes `B`, `K` on `W`,
  `Lg^*(δ_{Lp^*}) ≫ δ_{Lg^*} ≫ (c⁻¹ ⊗ c⁻¹) = c⁻¹ ≫ δ_{L(gp)^*}`. After `subst h` this is
  weil-conjectures's `leftDerivedUpperStarTensor_comp` through
  `comp_tensorHom_inv_eq_inv_comp_aux`.
- `nearbyCyclesAction_eq_comp` (by `rfl`) and `specialFibreAction_eq_comp`: the arithmetic
  actions `nearbyCyclesAction` and `specialFibreAction` are the pullback exchange of the Galois
  morphism of models `traitNearbyModelGalois f σ hσ`, respectively the comparison
  `pullbackSquareComparison` of its square of special fibres, followed by `Ψ`, respectively
  `Li^*`, of the inverse composition isomorphism. For `specialFibreAction_eq_comp` the
  definition is unfolded and the composition isomorphism and the two occurrences of the
  comparison of the square are replaced by variables (local tactic `generalize_closed_app`,
  which adds the equation `t = x` and keeps the proof term `(fun key => key t rfl) p`); the two
  variables are then equal and the remaining goal is closed by `rfl`.

## The base complex

- `strictBaseLineTensorIso_hom`: `(strictBaseLineTensorIso f Λ W₀ B).hom` is the oplax tensor
  map `δ` of `Lp^*` at `(B, W₀|_X)` (`Functor.Monoidal.μIso_inv`).
- `isDualizable_strictBaseLine`: if `W₀` is dualizable, so is `W`, by `IsDualizable.map` for
  the monoidal functors `L(f ≫ endTraitBase k)^*` and `Lp^*`.
- `isDualizable_baseLineCoefficientChange`: if `W₀` is dualizable, so is
  `T_a W₀ = baseLineCoefficientChange a W₀`. The functor `T_a` is the left derived functor of
  `Mod.extendScalars (coefficientMap a (Spec k))`, which is monoidal
  (`Mod.extendScalarsMonoidal`), a left adjoint (`Mod.extendRestrictAdjunction`) and preserves
  flat objects (`Mod.extendScalars_preservesFlat`, with the symmetric monoidal structure
  `proEtSheafSymmetricCategory (Spec k)` on pro-étale sheaves); so it is monoidal by
  `Functor.leftDerivedFunctorMonoidal`, and `IsDualizable.map` applies.

## Imports

The module imports the statement's module `LocalFourierBaseChange`, the Library modules
`NearbySpecializationProof`, `NearbyCycleCoefficientsProof` and `ChartSpecializationTwist`, the
tactic `Langlands.Tactic.GeneralizeUnchecked`, and the weil-conjectures modules
`WeilConjectures.SixFunctors.NearbyCycles.ExchangeCoherence`,
`WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange`,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.MonoidalCompDerived`,
`WeilConjectures.Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence` and
`WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalStructure`. Like the
statement's
module, it removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` and makes `HasDerivedCategory.ofIsGrothendieckAbelian` a
local instance; it also removes `WeilConjectures.CompletedCoefficientPushforward.hasDerived`.
