import Langlands.Correspondence.Laumon.ChartConeActionTrait

/-!
# Equivariance of the strict-chart specialization cone
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone

open Langlands.CategoryTheory (FunctorialCone)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))


open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `chart_generalize_app c => x hx` replaces the first closed application `t` of the constant `c`
occurring in the goal by a new variable `x`, adding the hypothesis `hx : t = x`; the proof term
is `(fun key => key t rfl) p`, so that the kernel checks the rest with `x` in place of `t`. -/
local elab "chart_generalize_app " c:ident " => " x:ident hx:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo c
  let g ← getMainGoal
  let tag ← g.getTag
  let tgt := (← instantiateMVars (← g.getType)).headBeta
  let some t := tgt.find? (fun e => e.isAppOf declName && !e.hasLooseBVars)
    | throwError "generalize_app: no closed application of {declName} in the goal"
  let α ← inferType t
  let keyTy ← withLocalDeclD x.getId α fun xv => do
    let tgt' := tgt.replace (fun e => if e == t then some xv else none)
    withLocalDeclD hx.getId (← mkEq t xv) fun hxv => mkForallFVars #[xv, hxv] tgt'
  let gNew ← mkFreshExprSyntheticOpaqueMVar keyTy tag
  let key := Expr.lam `key keyTy (mkApp2 (.bvar 0) t (← mkEqRefl t)) .default
  g.assign (mkApp key gNew)
  let (_, g') ← gNew.mvarId!.introN 2 [x.getId, hx.getId]
  replaceMainGoal [g']

section
variable (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)

/-- The morphism of cone triangles of the action. -/
def chartActTriangle : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
        ((chartSpecializationCone Λ f h).triangle (strictChartPullback Λ ι f B)) ⟶
      (chartSpecializationCone Λ f h).triangle (strictChartPullback Λ ι f B) :=
  FunctorialCone.exchangeTriangle
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f)
    (chartConeTriangleπ₂Iso Λ f h) (chartConeTriangle_mor₁ Λ f h)
    (chartConeTriangle_distinguished Λ f) _ _ (chartExchange Λ f σ hσ)
    (strictChartPullback Λ ι f B)
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)

theorem chartActTriangle_hom₃ : (chartActTriangle Λ f h B σ hσ).hom₃ = chartAct Λ f B σ hσ :=
  FunctorialCone.exchangeTriangle_hom₃
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    _ _ _ _ _ _ _ _ _ _

theorem chartActTriangle_hom₁ :
    (chartActTriangle Λ f h B σ hσ).hom₁ = specialFibreAction Λ f B σ hσ := by
  refine (FunctorialCone.exchangeTriangle_hom₁
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    _ _ _ _ _ _ _ _ _ (chartExchange_hom₁ Λ f σ hσ) _ _).trans ?_
  delta specialFibreAction
  chart_generalize_app leftDerivedUpperStarCompOfEq => ε₁ hε₁
  chart_generalize_app pullbackSquareComparison => π₁ hπ₁
  chart_generalize_app pullbackSquareComparison => π₂ hπ₂
  have e₁₂ : π₁ = π₂ := hπ₁.symm.trans hπ₂
  subst e₁₂
  rfl

theorem chartActTriangle_hom₂ :
    (chartActTriangle Λ f h B σ hσ).hom₂ = nearbyCyclesAction Λ f B σ hσ := by
  refine (FunctorialCone.exchangeTriangle_hom₂
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    _ _ _ _ _ _ _ _ _ (chartExchange_hom₂ Λ f h σ hσ) _ _).trans ?_
  delta nearbyCyclesAction
  chart_generalize_app leftDerivedUpperStarCompOfEq => ε₁ hε₁
  chart_generalize_app NearbyCyclesModel.Hom.pullbackExchange => π₁ hπ₁
  rfl

set_option maxHeartbeats 1000000 in
private theorem isIso_specialFibreAction : IsIso (specialFibreAction Λ f B σ hσ) := by
  delta specialFibreAction
  chart_generalize_app leftDerivedUpperStarCompOfEq => d hd
  chart_generalize_app pullbackSquareComparison => c hc
  exact Iso.isIso_hom (c.app _ ≪≫ (L(((traitNearbyModel ι f).i)^*⟦Λ⟧)).mapIso (d.symm.app B))

set_option maxHeartbeats 1000000 in
/-- The third component of the action triangle is an isomorphism: both triangles are
distinguished and the first two components are isomorphisms. -/
theorem isIso_chartActTriangle_hom₃ : IsIso (chartActTriangle Λ f h B σ hσ).hom₃ := by
  have h₁ := (congrArg IsIso (chartActTriangle_hom₁ Λ f h B σ hσ)).mpr
    (isIso_specialFibreAction Λ f B σ hσ)
  have h₂ := (congrArg IsIso (chartActTriangle_hom₂ Λ f h B σ hσ)).mpr
    (isIso_nearbyCyclesAction Λ B σ hσ)
  exact isIso₃_of_isIso₁₂ (chartActTriangle Λ f h B σ hσ)
    ((L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).map_distinguished _
      ((chartSpecializationCone Λ f h).triangle_distinguished _))
    ((chartSpecializationCone Λ f h).triangle_distinguished _) h₁ h₂

end

/-- The composition isomorphism of a factorization `𝟙 ≫ g = t` followed by `L(𝟙)^* ≅ 𝟭` is the
transport along `t = 𝟙 ≫ g`. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_id_left {S T : Scheme.{u}} {g t : S ⟶ T}
    (e : 𝟙 S ≫ g = t)
    (Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T))) :
    (leftDerivedUpperStarCompOfEq Λ e).hom.app Y ≫
        (leftDerivedUpperStarId Λ S).hom.app (L((g)^*⟦Λ⟧).obj Y) =
      eqToHom (by rw [← e, Category.id_comp]; rfl) := by
  subst e
  exact leftDerivedUpperStarComp_id_left_app Λ g Y

/-- An isomorphism `a : L(s)^* Y ⟶ Y` for an endomorphism `s = 𝟙` such that
`a = c ≫ L(s)^* a ≫ a`, where `c` is the composition isomorphism of `s ≫ s = s`, is the
identification `L(𝟙)^* ≅ 𝟭`. -/
theorem eq_leftDerivedUpperStarId_of_idem {S : Scheme.{u}} {s : S ⟶ S} (es : s = 𝟙 S)
    (e : s ≫ s = s)
    (Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
      (condensedRingObj Λ S)))
    (a : L((s)^*⟦Λ⟧).obj Y ⟶ Y) [IsIso a]
    (ha : a = (leftDerivedUpperStarCompOfEq Λ e).hom.app Y ≫ L((s)^*⟦Λ⟧).map a ≫ a) :
    a = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj Y) es) ≫
      (leftDerivedUpperStarId Λ S).hom.app Y := by
  subst es
  have hc := leftDerivedUpperStarCompOfEq_hom_app_id_left Λ e Y
  rw [eqToHom_refl] at hc
  have h1 : (leftDerivedUpperStarCompOfEq Λ e).hom.app Y ≫ L((𝟙 S)^*⟦Λ⟧).map a = 𝟙 _ := by
    rw [← cancel_mono a, Category.assoc, ← ha, Category.id_comp]
  have h2 : L((𝟙 S)^*⟦Λ⟧).map a =
      (leftDerivedUpperStarId Λ S).hom.app (L((𝟙 S)^*⟦Λ⟧).obj Y) := by
    rw [← cancel_epi ((leftDerivedUpperStarCompOfEq Λ e).hom.app Y), h1, hc]
  have hn := (leftDerivedUpperStarId Λ S).hom.naturality a
  rw [h2] at hn
  rw [eqToHom_refl, Category.id_comp]
  exact ((cancel_epi _).1 hn).symm

section
variable (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))

/-- **Unit law of the action**: for `τ = 1` the action is `L(s_τ)^* ≅ L(𝟙)^* ≅ 𝟭`. -/
theorem chartActTriangle_hom₃_of_eq_one {τ : Gal(endGenericClosure k/endField k)}
    (hτ : (strictRingGalois τ).comp ι = ι) (hτ1 : τ = 1) :
    ∃ e : strictChartSpecialGalois f τ hτ = 𝟙 _,
      (chartActTriangle Λ f h B τ hτ).hom₃ = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj
          ((chartSpecializationCone Λ f h).functor.obj (strictChartPullback Λ ι f B))) e) ≫
        (leftDerivedUpperStarId Λ _).hom.app _ := by
  obtain ⟨e, he⟩ := chartAct_mul_of_eq Λ f B τ τ τ hτ hτ hτ (by rw [hτ1, mul_one])
  have es : strictChartSpecialGalois f τ hτ = 𝟙 _ := by
    subst hτ1
    exact strictChartSpecialGalois_one hτ
  have := isIso_chartActTriangle_hom₃ Λ f h B τ hτ
  refine ⟨es, eq_leftDerivedUpperStarId_of_idem Λ es e _ _ ?_⟩
  rw [chartActTriangle_hom₃]
  exact he

private theorem action_comp_congr {D : Type*} [Category D] {Y : D} {F G H : D ⥤ D}
    (c : H.obj Y ⟶ F.obj (G.obj Y))
    {a a' : F.obj Y ⟶ Y} {b b' : G.obj Y ⟶ Y} {d d' : H.obj Y ⟶ Y}
    (ha : a = a') (hb : b = b') (hd : d = d') (hcomp : d' = c ≫ F.map b' ≫ a') :
    d = c ≫ F.map b ≫ a := by
  subst a' b' d'
  exact hcomp

set_option maxHeartbeats 1000000 in
/-- **Composition law of the action** on the third components of the action triangles, for
every `τ` equal to `σ * σ'`. -/
theorem chartActTriangle_hom₃_mul_of_eq (σ σ' τ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hτ : (strictRingGalois τ).comp ι = ι) (hτσ : τ = σ * σ') :
    ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
        strictChartSpecialGalois f τ hτ,
      (chartActTriangle Λ f h B τ hτ).hom₃ = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (chartActTriangle Λ f h B σ' hσ').hom₃ ≫
        (chartActTriangle Λ f h B σ hσ).hom₃ := by
  obtain ⟨e, he⟩ := chartAct_mul_of_eq Λ f B σ σ' τ hσ hσ' hτ hτσ
  refine ⟨e, ?_⟩
  chart_generalize_app leftDerivedUpperStarCompOfEq => c hc
  revert he
  chart_generalize_app leftDerivedUpperStarCompOfEq => c' hc'
  intro he
  have hcc' : c' = c := hc'.symm.trans hc
  subst hcc'
  exact action_comp_congr (c'.hom.app _)
    (chartActTriangle_hom₃ Λ f h B σ hσ) (chartActTriangle_hom₃ Λ f h B σ' hσ')
    (chartActTriangle_hom₃ Λ f h B τ hτ) he

end

section System

variable (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (coeff : ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).obj
        ((chartSpecializationCone Λ f h).functor.obj K) ⟶
      (chartSpecializationCone Λ' f h).functor.obj
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K))

/-- The functorial cones of specialization of the strict chart with the arithmetic action, for
given coefficient comparisons `coeff`. -/
def chartConeSystem : VanishingCyclesConeSystem ι f where
  cone Λ _ _ := chartSpecializationCone Λ f h
  act Λ _ _ B σ hσ := (chartActTriangle Λ f h B σ hσ).hom₃
  coeff := coeff

set_option maxHeartbeats 1000000 in
/-- The strict-chart cone system is equivariant for every choice of coefficient comparisons. -/
theorem chartConeSystem_isEquivariant : (chartConeSystem f h coeff).IsEquivariant := by
  refine ⟨fun Λ _ _ B σ hσ => ⟨chartActTriangle Λ f h B σ hσ, chartActTriangle_hom₁ Λ f h B σ hσ,
    chartActTriangle_hom₂ Λ f h B σ hσ, rfl⟩,
    fun Λ _ _ B h1 => chartActTriangle_hom₃_of_eq_one Λ f h B h1 rfl,
    fun Λ _ _ B σ σ' τ hσ hσ' hτ hτσ => ?_,
    fun Λ _ _ B B' g σ hσ => ?_⟩
  · obtain ⟨e, he⟩ := chartActTriangle_hom₃_mul_of_eq Λ f h B σ σ' τ hσ hσ' hτ hτσ
    refine ⟨e, ?_⟩
    chart_generalize_app leftDerivedUpperStarCompOfEq => c hc
    revert he
    chart_generalize_app leftDerivedUpperStarCompOfEq => c' hc'
    intro he
    have hcc' : c' = c := hc'.symm.trans hc
    subst hcc'
    exact he
  · dsimp only [chartConeSystem]
    rw [chartActTriangle_hom₃, chartActTriangle_hom₃]
    exact chartAct_naturality Λ f g σ hσ

end System

end Langlands.Henniart.Laumon
