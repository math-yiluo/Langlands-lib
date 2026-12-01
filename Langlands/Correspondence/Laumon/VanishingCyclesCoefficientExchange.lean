import Langlands.Correspondence.Laumon.VanishingCycles
import WeilConjectures.CategoryTheory.Adjunction.MateCube
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullFac
import WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange
import Langlands.Correspondence.Laumon.NearbyCycleCoefficientsProof

/-!
# The prescribed components of the proper exchange under a change of coefficients

This module proves the third part of `VanishingCyclesProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`): for a coefficient change `α : Λ ⟶ Λ'` with
derived extension of scalars `T`, the two prescribed components of a proper exchange of
vanishing-cycles triangles, the base change map of the special-fibre square
(`baseChangeMap_extendScalars`) and the pushforward exchange of nearby cycles
(`pushforwardExchange_extendScalars`), commute with the coefficient comparisons.

Both identities are instances of the cube of mates `CategoryTheory.mateEquiv_app_cube`
(weil-conjectures): the base change maps, the pushforward comparisons `ρ_h` and the pushforward
exchange are mates, along the derived adjunctions `Lh^* ⊣ Rh_*` with coefficients `Λ` and `Λ'`, of
the pullback square comparisons, of the inverses of `derivedUpperStarExtendScalarsIso` and of the
pullback exchange. The face of the cube that has to be supplied is, for the base change map,
`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_cube` together with the composition
coherence `derivedUpperStarExtendScalarsIsoCompCoherence`, and for the pushforward exchange,
`NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app` (all in weil-conjectures), read
through `extendScalarsComparison_traitNearbyModel`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

universe v₁ v₂ u₁ u₂ in
/-- The component `α.app X`, as a definition that is not a structure projection. The kernel
compares two applications of a definition argument by argument, while it unfolds a projection such
as `NatTrans.app` before comparing its arguments; for the mates below, whose arguments agree only
up to unfolding of instances, the latter is too expensive. -/
private def natApp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    (α : F ⟶ G) (X : C) : F.obj X ⟶ G.obj X :=
  α.app X

open Lean Meta in
/-- Write every component `α.app X` in `e` as `natApp α X`, with the same arguments. -/
private def natAppify (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isAppOfArity ``NatTrans.app 8 then
      return .done (← mkAppOptM ``natApp (x.getAppArgs.map some))
    return .done x)

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Write every component of a natural transformation in the goal with `natApp`. The new goal is
related to the old one by type ascriptions, so that the kernel first compares a proof of the new
goal with the new goal, argument by argument at each `natApp`, and then the new goal with the old
one, which differ only by the unfolding of `natApp`. -/
local elab "natApp_goal" : tactic => withMainContext do
  let gt ← instantiateMVars (← getMainTarget)
  let gtNew ← natAppify gt
  let g ← getMainGoal
  let g' ← mkFreshExprSyntheticOpaqueMVar gtNew (← g.getTag)
  g.assign (← mkExpectedTypeHint (← mkExpectedTypeHint g' gtNew) gt)
  replaceMainGoal [g'.mvarId!]

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Write every component of a natural transformation in the hypothesis `h` with `natApp`. -/
local elab "natApp_at " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t ← instantiateMVars d.type
  let tNew ← natAppify t
  let g ← getMainGoal
  let g ← g.assert d.userName tNew (← mkExpectedTypeHint d.toExpr tNew)
  let g ← g.clear d.fvarId
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Close the goal with the term `e`, proved as an auxiliary theorem over the local context, so
that the kernel checks `e` against the goal on its own. -/
local elab "exact_aux " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let v ← Term.elabTermEnsuringType e gt
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasExprMVar then throwError "exact_aux: the term has unassigned metavariables"
  g.assign (← mkAuxTheorem gt v)
  replaceMainGoal []

section Abstract

variable {DY DX DY' DX' EY EX EY' EX' : Type*} [Category DY] [Category DX] [Category DY']
  [Category DX'] [Category EY] [Category EX] [Category EY'] [Category EX']
  {Lf : DY ⥤ DX} {Rf : DX ⥤ DY} {Lf' : DY' ⥤ DX'} {Rf' : DX' ⥤ DY'}
  {Mf : EY ⥤ EX} {Sf : EX ⥤ EY} {Mf' : EY' ⥤ EX'} {Sf' : EX' ⥤ EY'}
  {Gr : DY ⥤ DY'} {Hr : DX ⥤ DX'} {Gs : EY ⥤ EY'} {Hs : EX ⥤ EX'}
  {PY : DY ⥤ EY} {PX : DX ⥤ EX} {PY' : DY' ⥤ EY'} {PX' : DX' ⥤ EX'}

/-- The cube of mates of `CategoryTheory.mateEquiv_app_cube`, with invertible vertical faces
`πg`, `πg'`, rearranged so that their forward components appear, with all components written with
`natApp`. -/
private theorem mateEquiv_app_cube_of_iso (af : Lf ⊣ Rf) (af' : Lf' ⊣ Rf') (bf : Mf ⊣ Sf)
    (bf' : Mf' ⊣ Sf') (σr : Gr ⋙ Lf' ⟶ Lf ⋙ Hr) (σs : Gs ⋙ Mf' ⟶ Mf ⋙ Hs)
    (αf : PY ⋙ Mf ⟶ Lf ⋙ PX) (αf' : PY' ⋙ Mf' ⟶ Lf' ⋙ PX')
    (πg : Gr ⋙ PY' ≅ PY ⋙ Gs) (πg' : Hr ⋙ PX' ≅ PX ⋙ Hs)
    (h : ∀ M, Mf'.map (natApp πg.inv M) ≫ natApp αf' (Gr.obj M) ≫ PX'.map (natApp σr M) =
      natApp σs (PY.obj M) ≫ Hs.map (natApp αf M) ≫ natApp πg'.inv (Lf.obj M))
    (ρf : Rf ⋙ PY ⟶ PX ⋙ Sf) (hρf : ρf = mateEquiv af bf αf)
    (ρf' : Rf' ⋙ PY' ⟶ PX' ⋙ Sf') (hρf' : ρf' = mateEquiv af' bf' αf') (K : DX) :
    PY'.map (natApp (mateEquiv af af' σr) K) ≫ natApp ρf' (Hr.obj K) ≫
        Sf'.map (natApp πg'.hom K) =
      natApp πg.hom (Rf.obj K) ≫ Gs.map (natApp ρf K) ≫
        natApp (mateEquiv bf bf' σs) (PX.obj K) := by
  subst hρf hρf'
  unfold natApp at h ⊢
  have hc := mateEquiv_app_cube af af' bf bf' σr σs αf αf' πg.inv πg'.inv h K
  rw [← cancel_epi (πg.inv.app (Rf.obj K)), reassoc_of% hc]
  simp only [Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The cube of mates of `CategoryTheory.mateEquiv_app_cube`, with invertible faces `πr`, `πs`
for the left adjoints, with the hypothesis written with their forward components, and with the
two vertical faces given componentwise by `eY`, `cY` and `eX`, `cX`; the components of the
hypothesis and of the conclusion are written with `natApp`. -/
private theorem mateEquiv_app_cube_of_iso' (af : Lf ⊣ Rf) (af' : Lf' ⊣ Rf') (bf : Mf ⊣ Sf)
    (bf' : Mf' ⊣ Sf') (πr : Lf ⋙ Hr ≅ Gr ⋙ Lf') (πs : Mf ⋙ Hs ≅ Gs ⋙ Mf')
    (αf : PY ⋙ Mf ⟶ Lf ⋙ PX) (αf' : PY' ⋙ Mf' ⟶ Lf' ⋙ PX')
    (αg : PY ⋙ Gs ⟶ Gr ⋙ PY') (αg' : PX ⋙ Hs ⟶ Hr ⋙ PX')
    (eY cY : ∀ M, Gs.obj (PY.obj M) ⟶ PY'.obj (Gr.obj M))
    (heY : ∀ M, eY M = αg.app M) (hcY : ∀ M, cY M = αg.app M)
    (eX cX : ∀ M, Hs.obj (PX.obj M) ⟶ PX'.obj (Hr.obj M))
    (heX : ∀ M, eX M = αg'.app M) (hcX : ∀ M, cX M = αg'.app M)
    (W : ∀ M, Hs.map (natApp αf M) ≫ eX (Lf.obj M) ≫ PX'.map (natApp πr.hom M) =
      natApp πs.hom (PY.obj M) ≫ Mf'.map (eY M) ≫ natApp αf' (Gr.obj M))
    (χ : Rf ⋙ PY ⟶ PX ⋙ Sf) (hχ : χ = mateEquiv af bf αf)
    (χ' : Rf' ⋙ PY' ⟶ PX' ⋙ Sf') (hχ' : χ' = mateEquiv af' bf' αf')
    (ρr : Rf ⋙ Gr ⟶ Hr ⋙ Rf') (hρr : ρr = mateEquiv af af' πr.inv)
    (ρs : Sf ⋙ Gs ⟶ Hs ⋙ Sf') (hρs : ρs = mateEquiv bf bf' πs.inv) (K : DX) :
    Gs.map (natApp χ K) ≫ natApp ρs (PX.obj K) ≫ Sf'.map (cX K) =
      cY (Rf.obj K) ≫ PY'.map (natApp ρr K) ≫ natApp χ' (Hr.obj K) := by
  unfold natApp at W ⊢
  have h : ∀ M, Mf'.map (αg.app M) ≫ αf'.app (Gr.obj M) ≫ PX'.map (πr.inv.app M) =
      πs.inv.app (PY.obj M) ≫ Hs.map (αf.app M) ≫ αg'.app (Lf.obj M) := by
    intro M
    have hW := W M
    rw [heX, heY] at hW
    rw [← cancel_epi (πs.hom.app (PY.obj M)), Iso.hom_inv_id_app_assoc, ← reassoc_of% hW]
    simp only [← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  subst hχ hχ' hρr hρs
  rw [hcX, hcY]
  exact (mateEquiv_app_cube af af' bf bf' πr.inv πs.inv αf αf' αg αg' h K).symm

end Abstract

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (α : Λ ⟶ Λ') [IsMonHom α]
  {k : Type u} [Field k]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
  {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
  {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)}
  {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}

/-- The base change map of the special-fibre square commutes with the coefficient comparisons:
the first identity of the third part of `VanishingCyclesProperExchangeStatement`. -/
theorem baseChangeMap_extendScalars
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))) :
    (L(Mod.extendScalars (coefficientMap α (strictChartSpecial ι₂ f₂)))).map
          ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
            (derivedUpperStarLowerStarAdjunction Λ a')
            (pullbackSquareComparison Λ sq).hom).app K) ≫
        (derivedUpperStarExtendScalarsPushHom α a').app
          (L(((traitNearbyModel ι₁ f₁).i)^*⟦Λ⟧).obj K) ≫
        R((a')_*⟦Λ'⟧).map
          ((derivedUpperStarExtendScalarsIso α (traitNearbyModel ι₁ f₁).i).hom.app K) =
      (derivedUpperStarExtendScalarsIso α (traitNearbyModel ι₂ f₂).i).hom.app
          (R((a)_*⟦Λ⟧).obj K) ≫
        L(((traitNearbyModel ι₂ f₂).i)^*⟦Λ'⟧).map
          ((derivedUpperStarExtendScalarsPushHom α a).app K) ≫
        (mateEquiv (derivedUpperStarLowerStarAdjunction Λ' a)
          (derivedUpperStarLowerStarAdjunction Λ' a')
          (pullbackSquareComparison Λ' sq).hom).app
            ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) := by
  have hc := derivedUpperStarExtendScalarsIso_cube α sq
    (derivedUpperStarExtendScalarsIsoCompCoherence α _ _)
    (derivedUpperStarExtendScalarsIsoCompCoherence α _ _)
  natApp_at hc
  natApp_goal
  exact_aux (mateEquiv_app_cube_of_iso (derivedUpperStarLowerStarAdjunction Λ a)
    (derivedUpperStarLowerStarAdjunction Λ a') (derivedUpperStarLowerStarAdjunction Λ' a)
    (derivedUpperStarLowerStarAdjunction Λ' a') (pullbackSquareComparison Λ sq).hom
    (pullbackSquareComparison Λ' sq).hom (derivedUpperStarExtendScalarsIso α a).inv
    (derivedUpperStarExtendScalarsIso α a').inv
    (derivedUpperStarExtendScalarsIso α (traitNearbyModel ι₂ f₂).i)
    (derivedUpperStarExtendScalarsIso α (traitNearbyModel ι₁ f₁).i) hc _ rfl _ rfl K)

/-- The comparison `T Ψ_M ⟶ Ψ_M T` of the nearby cycles `Ψ_M = Li^* Rj_* Lε^*` of a model `M`
with the derived extension of scalars `T` along `α`, as a natural transformation: its component
at `A` is `NearbyCyclesModel.extendScalarsComparison α A` (`coeffNat_app`). -/
private noncomputable def coeffNat {X X' : Scheme.{u}} (M : NearbyCyclesModel X X') :=
  Functor.whiskerLeft (L((M.ε)^*⟦Λ⟧) ⋙ R((M.j)_*⟦Λ⟧)) (derivedUpperStarExtendScalarsIso α M.i).hom ≫
    Functor.whiskerRight
      (Functor.whiskerLeft L((M.ε)^*⟦Λ⟧) (derivedUpperStarExtendScalarsPushHom α M.j) ≫
        Functor.whiskerRight (derivedUpperStarExtendScalarsIso α M.ε).hom R((M.j)_*⟦Λ'⟧))
      L((M.i)^*⟦Λ'⟧)

private theorem coeffNat_app {X X' : Scheme.{u}} (M : NearbyCyclesModel X X')
    (A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    M.extendScalarsComparison α A = (coeffNat α M).app A :=
  rfl

private theorem chartNearbyCyclesCoefficientMap_eq_coeffNat_app {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartNearbyCyclesCoefficientMap f α K = (coeffNat α (traitNearbyModel ι f)).app K :=
  (extendScalarsComparison_traitNearbyModel α f K).symm.trans (coeffNat_app α _ K)

/-- The pushforward exchange of nearby cycles commutes with the coefficient comparisons: the
second identity of the third part of `VanishingCyclesProperExchangeStatement`. -/
theorem pushforwardExchange_extendScalars
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a')
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))) :
    (L(Mod.extendScalars (coefficientMap α (strictChartSpecial ι₂ f₂)))).map
          ((φ.pushforwardExchange Λ).app K) ≫
        (derivedUpperStarExtendScalarsPushHom α a').app
          (((traitNearbyModel ι₁ f₁).nearbyCycles Λ).obj K) ≫
        R((a')_*⟦Λ'⟧).map (chartNearbyCyclesCoefficientMap f₁ α K) =
      chartNearbyCyclesCoefficientMap f₂ α (R((a)_*⟦Λ⟧).obj K) ≫
        ((traitNearbyModel ι₂ f₂).nearbyCycles Λ').map
          ((derivedUpperStarExtendScalarsPushHom α a).app K) ≫
        (φ.pushforwardExchange Λ').app
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) := by
  have hW := NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app α φ
  natApp_at hW
  natApp_goal
  exact_aux (mateEquiv_app_cube_of_iso' (derivedUpperStarLowerStarAdjunction Λ a)
    (derivedUpperStarLowerStarAdjunction Λ' a) (derivedUpperStarLowerStarAdjunction Λ a')
    (derivedUpperStarLowerStarAdjunction Λ' a') (derivedUpperStarExtendScalarsIso α a)
    (derivedUpperStarExtendScalarsIso α a') (φ.pullbackExchange Λ) (φ.pullbackExchange Λ')
    (coeffNat α (traitNearbyModel ι₂ f₂)) (coeffNat α (traitNearbyModel ι₁ f₁))
    ((traitNearbyModel ι₂ f₂).extendScalarsComparison α) (chartNearbyCyclesCoefficientMap f₂ α)
    (coeffNat_app α _) (chartNearbyCyclesCoefficientMap_eq_coeffNat_app α f₂)
    ((traitNearbyModel ι₁ f₁).extendScalarsComparison α) (chartNearbyCyclesCoefficientMap f₁ α)
    (coeffNat_app α _) (chartNearbyCyclesCoefficientMap_eq_coeffNat_app α f₁) hW
    _ rfl _ rfl _ rfl _ rfl K)

end Langlands.Henniart.Laumon
