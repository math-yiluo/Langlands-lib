import Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange
import WeilConjectures.WeilSheaf.SmoothPurityCoefficientPullShift
import WeilConjectures.Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Proper exchange of vanishing-cycles triangles with changed coefficients

This module proves the fourth part of `VanishingCyclesProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`), `exists_properExchange_extendScalars`: for a
coefficient change `α : Λ ⟶ Λ'` and systems of maps `S₁`, `S₂` on the vanishing cycles of two
strict charts, every proper exchange `θ` of vanishing-cycles triangles with coefficients `Λ` gives
a proper exchange `θ'` with coefficients `Λ'` whose third component corresponds to that of `θ`
under the coefficient comparisons, provided the pushforward comparison `ρ_a` at `K` and the
coefficient comparison of nearby cycles at `Ra_* K` are invertible.

The morphism is `θ' = γ⁻¹ ≫ T(θ) ≫ δ`. Here `γ` is the composite of the morphism of triangles of
part 1 of `S₂.IsCoefficientCompatible` at `Ra_* K` and of the morphism of triangles of part 1 of
`S₂.IsFunctorial` at `ρ_a`, invertible under the two hypotheses; `δ` is the morphism of triangles
given by the comparison `ρ_{a'}`, which commutes with the shifts
(`commShift_derivedUpperStarExtendScalarsPushHom`), followed by `Ra'_*` of the morphism of
triangles of part 1 of `S₁.IsCoefficientCompatible` at `K`. The first two components of `θ'` are
the prescribed ones by the identities of `Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange`,
and its third component satisfies `IsProperExchangeCoefficientCompatible` by construction; the
bookkeeping is done in arbitrary categories in `exists_triangle_hom_of_comp_hom`.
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
compares two applications of a definition argument by argument, while it unfolds a projection
such as `NatTrans.app` and reduces the projected structure before comparing its arguments; for the
terms below, whose implicit arguments agree only up to unfolding of instances, the latter is too
expensive. -/
private def appR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    (α : F ⟶ G) (X : C) : F.obj X ⟶ G.obj X :=
  α.app X

universe v u₁ in
/-- The composite `f ≫ g`, as a definition that is not a structure projection (see `appR`). -/
private def compR {C : Type u₁} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

universe v₁ v₂ u₁ u₂ in
/-- The image `F.map f`, as a definition that is not a structure projection (see `appR`). -/
private def mapR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    {X Y : C} (f : X ⟶ Y) : F.obj X ⟶ F.obj Y :=
  F.map f

open Lean Meta in
/-- Write every component `α.app X`, composite `f ≫ g` and image `F.map f` in `e` with `appR`,
`compR` and `mapR`, with the same arguments. -/
private def regularize (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isAppOfArity ``NatTrans.app 8 then
      return .done (← mkAppOptM ``appR (x.getAppArgs.map some))
    if x.isAppOfArity ``CategoryStruct.comp 7 then
      let a := x.getAppArgs
      if a[1]!.isAppOfArity ``Category.toCategoryStruct 2 then
        return .done (← mkAppOptM ``compR
          #[a[0]!, a[1]!.appArg!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!])
    if x.isAppOfArity ``Prefunctor.map 8 then
      let a := x.getAppArgs
      if a[4]!.isAppOfArity ``Functor.toPrefunctor 5 then
        let b := a[4]!.getAppArgs
        return .done (← mkAppOptM ``mapR #[b[0]!, b[1]!, b[2]!, b[3]!, b[4]!, a[5]!, a[6]!, a[7]!])
    return .done x)

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Write the goal with `regularize`. The new goal is related to the old one by type ascriptions,
so that the kernel compares a proof of the new goal with the new goal, and the new goal with the
old one, which differ only by the unfolding of `appR`, `compR` and `mapR`. -/
local elab "regularize_goal" : tactic => withMainContext do
  let gt ← instantiateMVars (← getMainTarget)
  let gtNew ← regularize gt
  let g ← getMainGoal
  let g' ← mkFreshExprSyntheticOpaqueMVar gtNew (← g.getTag)
  g.assign (← mkExpectedTypeHint (← mkExpectedTypeHint g' gtNew) gt)
  replaceMainGoal [g'.mvarId!]

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Write the hypotheses `hᵢ` with `regularize`. -/
local elab "regularize_at " "[" hs:ident,* "]" : tactic => do
  for h in hs.getElems do
    withMainContext do
      let d ← getLocalDeclFromUserName h.getId
      let t ← instantiateMVars d.type
      let tNew ← regularize t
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

variable {E₁ E₂ E₁' E₂' : Type*} [Category E₁] [Category E₂] [Category E₁'] [Category E₂']
  [HasShift E₁ ℤ] [HasShift E₂ ℤ] [HasShift E₁' ℤ] [HasShift E₂' ℤ]
  {R : E₁ ⥤ E₂} {T₂ : E₂ ⥤ E₂'} {T₁ : E₁ ⥤ E₁'} {R' : E₁' ⥤ E₂'}

/-- The morphism of triangles `T₂ (R A) ⟶ R' (T₁ A)` given by a natural transformation
`ρ : R ⋙ T₂ ⟶ T₁ ⋙ R'` commuting with the shifts. -/
private def mapTriangleCompHom [R.CommShift ℤ] [T₂.CommShift ℤ] [T₁.CommShift ℤ] [R'.CommShift ℤ]
    (ρ : R ⋙ T₂ ⟶ T₁ ⋙ R') [NatTrans.CommShift ρ ℤ]
    (A : Triangle E₁) :
    T₂.mapTriangle.obj (R.mapTriangle.obj A) ⟶ R'.mapTriangle.obj (T₁.mapTriangle.obj A) :=
  Triangle.homMk _ _ (ρ.app A.obj₁) (ρ.app A.obj₂) (ρ.app A.obj₃) (ρ.naturality A.mor₁)
    (ρ.naturality A.mor₂) (by
      have h := NatTrans.shift_app_comm ρ (1 : ℤ) A.obj₁
      rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h
      dsimp at h ⊢
      simp only [Category.assoc] at h
      simp only [Functor.map_comp, Category.assoc]
      rw [h]
      exact ρ.naturality_assoc A.mor₃ _)

/-- A morphism of triangles `θ : A₂ ⟶ R A₁` and morphisms of triangles `θc ≫ θf : T₂ A₂ ⟶ A₂'`
(invertible) and `θ₁ : T₁ A₁ ⟶ A₁'` give a morphism of triangles `θ' : A₂' ⟶ R' A₁'` with
prescribed first two components `b₁`, `b₂`, provided `T₂ θ`, then `ρ`, then `R' θ₁` agrees with
`θc ≫ θf` followed by `b₁`, `b₂` on the first two components; the third component of `θ'` then
satisfies the same identity. The components of `θ`, `θ₁`, `θc` and `θf` are given by equations,
and the compatibilities with the shifts are arguments rather than instances, so that all of them
are matched with the given morphisms. -/
private theorem exists_triangle_hom_of_comp_hom {_ : R.CommShift ℤ} {_ : T₂.CommShift ℤ}
    {_ : T₁.CommShift ℤ} {_ : R'.CommShift ℤ}
    (ρ : R ⋙ T₂ ⟶ T₁ ⋙ R') (_ : NatTrans.CommShift ρ ℤ)
    {A₂ : Triangle E₂} {A₁ : Triangle E₁} {B₂ A₂' : Triangle E₂'} {A₁' : Triangle E₁'}
    (θ : A₂ ⟶ R.mapTriangle.obj A₁) (θc : T₂.mapTriangle.obj A₂ ⟶ B₂) (θf : B₂ ⟶ A₂')
    (_ : IsIso θc) (_ : IsIso θf) (θ₁ : T₁.mapTriangle.obj A₁ ⟶ A₁')
    {x₁ : A₂.obj₁ ⟶ R.obj A₁.obj₁} {x₂ : A₂.obj₂ ⟶ R.obj A₁.obj₂}
    {y₁ : T₁.obj A₁.obj₁ ⟶ A₁'.obj₁} {y₂ : T₁.obj A₁.obj₂ ⟶ A₁'.obj₂}
    {y₃ : T₁.obj A₁.obj₃ ⟶ A₁'.obj₃}
    {z₁ : T₂.obj A₂.obj₁ ⟶ B₂.obj₁} {z₂ : T₂.obj A₂.obj₂ ⟶ B₂.obj₂} {z₃ : T₂.obj A₂.obj₃ ⟶ B₂.obj₃}
    {w₁ : B₂.obj₁ ⟶ A₂'.obj₁} {w₂ : B₂.obj₂ ⟶ A₂'.obj₂} {w₃ : B₂.obj₃ ⟶ A₂'.obj₃}
    {b₁ : A₂'.obj₁ ⟶ R'.obj A₁'.obj₁} {b₂ : A₂'.obj₂ ⟶ R'.obj A₁'.obj₂}
    (hx₁ : θ.hom₁ = x₁) (hx₂ : θ.hom₂ = x₂) (hy₁ : θ₁.hom₁ = y₁) (hy₂ : θ₁.hom₂ = y₂)
    (hy₃ : θ₁.hom₃ = y₃) (hz₁ : θc.hom₁ = z₁) (hz₂ : θc.hom₂ = z₂) (hz₃ : θc.hom₃ = z₃)
    (hw₁ : θf.hom₁ = w₁) (hw₂ : θf.hom₂ = w₂) (hw₃ : θf.hom₃ = w₃)
    (h₁ : compR (mapR T₂ x₁) (compR (appR ρ A₁.obj₁) (mapR R' y₁)) = compR z₁ (compR w₁ b₁))
    (h₂ : compR (mapR T₂ x₂) (compR (appR ρ A₁.obj₂) (mapR R' y₂)) = compR z₂ (compR w₂ b₂)) :
    ∃ θ' : A₂' ⟶ R'.mapTriangle.obj A₁', (θ'.hom₁ = b₁ ∧ θ'.hom₂ = b₂) ∧
      compR (mapR T₂ θ.hom₃) (compR (appR ρ A₁.obj₃) (mapR R' y₃)) =
        compR z₃ (compR w₃ θ'.hom₃) := by
  unfold compR mapR appR at h₁ h₂ ⊢
  subst hx₁ hx₂ hy₁ hy₂ hy₃ hz₁ hz₂ hz₃ hw₁ hw₂ hw₃
  let γ := asIso (θc ≫ θf)
  refine ⟨γ.inv ≫ T₂.mapTriangle.map θ ≫ mapTriangleCompHom ρ A₁ ≫ R'.mapTriangle.map θ₁,
    ⟨?_, ?_⟩, ?_⟩
  · change γ.inv.hom₁ ≫ T₂.map θ.hom₁ ≫ ρ.app A₁.obj₁ ≫ R'.map θ₁.hom₁ = b₁
    rw [h₁, ← Category.assoc θc.hom₁, ← Pretriangulated.comp_hom₁]
    exact γ.inv_hom_id_triangle_hom₁_assoc b₁
  · change γ.inv.hom₂ ≫ T₂.map θ.hom₂ ≫ ρ.app A₁.obj₂ ≫ R'.map θ₁.hom₂ = b₂
    rw [h₂, ← Category.assoc θc.hom₂, ← Pretriangulated.comp_hom₂]
    exact γ.inv_hom_id_triangle_hom₂_assoc b₂
  · change _ = θc.hom₃ ≫ θf.hom₃ ≫ γ.inv.hom₃ ≫ T₂.map θ.hom₃ ≫ ρ.app A₁.obj₃ ≫
      R'.map θ₁.hom₃
    rw [← Category.assoc θc.hom₃, ← Pretriangulated.comp_hom₃]
    exact (γ.hom_inv_id_triangle_hom₃_assoc _).symm

/-- `Functor.map_isIso`, with the invertibility of `f` as an explicit argument, so that it is
matched up to unfolding of instances. -/
private theorem isIso_map_of_isIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y : C}
    (f : X ⟶ Y) (hf : IsIso f) :
    IsIso (F.map f) :=
  Functor.map_isIso F f

end Abstract

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (α : Λ ⟶ Λ') [IsMonHom α]

/-- The comparison `ρ_h : T Rh_* ⟶ Rh_* T` of the derived extension of scalars with the derived
pushforward commutes with the shifts: it is the mate, along adjunctions commuting with the shifts,
of the inverse of the pullback comparison, which commutes with the shifts. -/
theorem commShift_derivedUpperStarExtendScalarsPushHom {X Y : Scheme.{u}} (h : X ⟶ Y) :
    NatTrans.CommShift (derivedUpperStarExtendScalarsPushHom α h) ℤ := by
  have : NatTrans.CommShift (derivedUpperStarExtendScalarsIso α h).hom ℤ :=
    purity_commShift_derivedUpperStarExtendScalarsIso_hom α h
  exact NatTrans.CommShift.mateEquiv (derivedUpperStarLowerStarAdjunction Λ h)
    (derivedUpperStarLowerStarAdjunction Λ' h) (derivedUpperStarExtendScalarsIso α h).inv

variable {k : Type u} [Field k]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
  {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
  {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)}
  {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}

/-- The maps `Φ(g)` of a functorial system carry isomorphisms to isomorphisms. -/
theorem isIso_map_of_isFunctorial {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)} {S : VanishingCyclesMaps ι f} (hS : S.IsFunctorial)
    (Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ''] [IsCommMonObj Λ'']
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ'' (strictChart ι f)))} (g : K ⟶ K') (_ : IsIso g) :
    IsIso (S.map Λ'' g) :=
  ⟨S.map Λ'' (inv g), by rw [← hS.2.2 Λ'' g (inv g), IsIso.hom_inv_id, hS.2.1 Λ'' K],
    by rw [← hS.2.2 Λ'' (inv g) g, IsIso.inv_hom_id, hS.2.1 Λ'' K']⟩

set_option maxHeartbeats 1000000 in
/-- A proper exchange of vanishing-cycles triangles with coefficients `Λ` gives one with
coefficients `Λ'` whose third component corresponds to its own under the coefficient comparisons
of vanishing cycles, when the comparisons at the triangle of `Ra_* K` are invertible: the fourth
part of `VanishingCyclesProperExchangeStatement`. -/
theorem exists_properExchange_extendScalars
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a')
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    {S₁ : VanishingCyclesMaps ι₁ f₁} {S₂ : VanishingCyclesMaps ι₂ f₂}
    (hS₁ : S₁.IsSystem) (hS₂ : S₂.IsSystem)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
      (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K))
    (hθ : IsVanishingCyclesProperExchange Λ φ sq K θ)
    (hρ : IsIso ((derivedUpperStarExtendScalarsPushHom α a).app K))
    (hc : IsIso (chartNearbyCyclesCoefficientMap f₂ α (R((a)_*⟦Λ⟧).obj K))) :
    ∃ θ' : chartVanishingTriangle Λ' f₂ (R((a)_*⟦Λ'⟧).obj
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) ⟶
        (R((a')_*⟦Λ'⟧)).mapTriangle.obj (chartVanishingTriangle Λ' f₁
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)),
      IsVanishingCyclesProperExchange Λ' φ sq
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) θ' ∧
        IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ.hom₃ θ'.hom₃ := by
  obtain ⟨hθ₁, hθ₂⟩ := hθ
  obtain ⟨θc, hc₁, hc₂, hc₃⟩ := hS₂.2.2.1.1 α (R((a)_*⟦Λ⟧).obj K)
  obtain ⟨θf, hf₁, hf₂, hf₃⟩ := hS₂.1.1 Λ' ((derivedUpperStarExtendScalarsPushHom α a).app K)
  obtain ⟨θ₁, h₁₁, h₁₂, h₁₃⟩ := hS₁.2.2.1.1 α K
  have hθc : IsIso θc := by
    apply Triangle.isIso_of_isIsos
    · rw [hc₁]
      exact Iso.isIso_hom ((derivedUpperStarExtendScalarsIso α (traitNearbyModel ι₂ f₂).i).app
        (R((a)_*⟦Λ⟧).obj K))
    · rw [hc₂]; exact hc
    · rw [hc₃]; exact hS₂.2.2.1.2.1 α _ hc
  have hθf : IsIso θf := by
    apply Triangle.isIso_of_isIsos
    · rw [hf₁]; exact isIso_map_of_isIso _ _ hρ
    · rw [hf₂]; exact isIso_map_of_isIso _ _ hρ
    · rw [hf₃]; exact isIso_map_of_isFunctorial hS₂.1 Λ' _ hρ
  have e₁ := baseChangeMap_extendScalars α sq K
  have e₂ := pushforwardExchange_extendScalars α φ K
  regularize_at [hθ₁, hθ₂, h₁₁, h₁₂, h₁₃, hc₁, hc₂, hc₃, hf₁, hf₂, hf₃, e₁, e₂]
  unfold IsVanishingCyclesProperExchange IsProperExchangeCoefficientCompatible
  regularize_goal
  exact_aux exists_triangle_hom_of_comp_hom (derivedUpperStarExtendScalarsPushHom α a')
    (commShift_derivedUpperStarExtendScalarsPushHom α a') θ θc θf hθc hθf θ₁ hθ₁ hθ₂ h₁₁ h₁₂ h₁₃
    hc₁ hc₂ hc₃ hf₁ hf₂ hf₃ e₁ e₂

end Langlands.Henniart.Laumon
