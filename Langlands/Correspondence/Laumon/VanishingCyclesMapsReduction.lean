import Langlands.Correspondence.Laumon.VanishingCyclesFunctorialConeStatement
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle

/-!
# Maps on the vanishing cycles from functorial cones

This module proves `VanishingCyclesMapsReductionStatement`: functorial cones of specialization on a
strict chart, with an action and coefficient comparisons satisfying their relations
(`VanishingCyclesConeSystem` with `IsEquivariant` and `IsCoefficientCompatible`), give maps on the
chosen vanishing cycles `Φ(K)` satisfying `VanishingCyclesMaps.IsFunctorial`,
`VanishingCyclesMaps.IsEquivariant` and `VanishingCyclesMaps.IsCoefficientCompatible`.

The chosen triangles `chartVanishingTriangle Λ f K` are distinguished triangles on the components
of `chartSpecializationNatTrans Λ f` (`chartVanishingTriangle_distinguished`), so the maps of the
system are carried to `Φ` by `FunctorialCone.transportMap` and `FunctorialCone.transportHom`
(`VanishingCyclesConeSystem.toMaps`), and each clause follows from the corresponding clause for
the cones by a transport lemma of `Langlands.CategoryTheory.FunctorialCone`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

variable {k : Type u} [Field k]

/-- The derived extension of scalars along a coefficient change is triangulated. -/
instance isTriangulated_leftDerivedExtendScalars_coefficientMap
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] (Y : Scheme.{u}) :
    (L(Mod.extendScalars (coefficientMap a Y))).IsTriangulated :=
  letI := proEtSheafSymmetricCategory Y
  Mod.isTriangulated_leftDerivedExtendScalars (coefficientMap a Y)

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `generalize_app c => x hx` replaces the first closed application `t` of the constant `c`
occurring in the goal by a new variable `x`, adding the hypothesis `hx : t = x`. Only occurrences
syntactically equal to `t` are replaced, and `t` is taken verbatim from the goal rather than
elaborated again.

The proof term is `(fun key => key t rfl) p` with `p : ∀ x, t = x → goal[x]`, rather than the
`p t rfl` produced by `generalize`. Instantiating metavariables beta-reduces applications of an
assigned metavariable, so `p t rfl` would substitute `t` back for `x` in the final proof term;
with a `fun` in head position no such reduction happens, and the kernel checks the rest of the
proof with the variable `x` in place of `t`. This matters when `t` is a definition whose unfolding
is expensive (here `leftDerivedUpperStarCompOfEq`, defined by `Eq.rec`) and the terms to be
compared differ only in proofs nested under `t`. -/
elab "generalize_app " c:ident " => " x:ident hx:ident : tactic => withMainContext do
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

/-- The unit law of an action, `φ = L(g)^* ≅ L(𝟙)^* ≅ 𝟭` for `g = 𝟙`, transported from the third
vertices of a functorial cone to a family of distinguished triangles on its morphisms. -/
theorem transportHom_leftDerivedUpperStarId {C : Type*} [Category C]
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {Y : Scheme.{u}} {F G : C ⥤ DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))}
    {α : F ⟶ G} (H : FunctorialCone α)
    {Z : C → DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))}
    {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (shiftFunctor _ (1 : ℤ)).obj (F.obj X)}
    (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang _) {g : Y ⟶ Y} (e : g = 𝟙 Y)
    (X : C) (φ : (L((g)^*⟦Λ⟧)).obj (H.functor.obj X) ⟶ H.functor.obj X)
    (h : φ = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj (H.functor.obj X)) e) ≫
      (leftDerivedUpperStarId Λ Y).hom.app (H.functor.obj X)) :
    H.transportHom hd H hd L((g)^*⟦Λ⟧) φ =
      eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj (Z X)) e) ≫
        (leftDerivedUpperStarId Λ Y).hom.app (Z X) := by
  subst e
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  exact H.transportHom_eq_app hd (leftDerivedUpperStarId Λ Y).hom φ h

section Transport

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

/-- The maps on the chosen vanishing cycles transported from a system of functorial cones. -/
def VanishingCyclesConeSystem.toMaps (S : VanishingCyclesConeSystem ι f) :
    VanishingCyclesMaps ι f where
  map Λ _ _ _ _ g := (S.cone Λ).transportMap (chartVanishingTriangle_distinguished Λ (ι := ι) f) g
  act Λ _ _ B σ hσ := (S.cone Λ).transportHom (chartVanishingTriangle_distinguished Λ (ι := ι) f)
    (S.cone Λ) (chartVanishingTriangle_distinguished Λ (ι := ι) f) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
    (S.act Λ B σ hσ)
  coeff {Λ Λ'} _ _ _ _ a _ K := (S.cone Λ).transportHom (chartVanishingTriangle_distinguished Λ (ι := ι) f)
    (S.cone Λ') (chartVanishingTriangle_distinguished Λ' (ι := ι) f)
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))) (S.coeff a K)
  generic _ _ _ _ := 0

namespace VanishingCyclesConeSystem

variable (S : VanishingCyclesConeSystem ι f)

/-- The maps `Φ(g)` of `toMaps` are the transported maps of the cone functor. -/
theorem toMaps_map (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') :
    S.toMaps.map Λ g = (S.cone Λ).transportMap (chartVanishingTriangle_distinguished Λ (ι := ι) f) g :=
  rfl

/-- The action of `toMaps` is the transported action of the system. -/
theorem toMaps_act (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    S.toMaps.act Λ B σ hσ = (S.cone Λ).transportHom (chartVanishingTriangle_distinguished Λ (ι := ι) f)
      (S.cone Λ) (chartVanishingTriangle_distinguished Λ (ι := ι) f)
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) (S.act Λ B σ hσ) :=
  rfl

/-- The coefficient comparisons of `toMaps` are the transported comparisons of the system. -/
theorem toMaps_coeff {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))) :
    S.toMaps.coeff a K = (S.cone Λ).transportHom (chartVanishingTriangle_distinguished Λ (ι := ι) f)
      (S.cone Λ') (chartVanishingTriangle_distinguished Λ' (ι := ι) f)
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))) (S.coeff a K) :=
  rfl

/-- The transported maps `Φ(g)` are functorial and compatible with the triangles. -/
theorem toMaps_isFunctorial : S.toMaps.IsFunctorial := by
  refine ⟨fun Λ _ _ K K' g => ?_, fun Λ _ _ K => ?_, fun Λ _ _ K K' K'' g h => ?_⟩
  · exact (S.cone Λ).exists_triangleHom_transportMap (chartVanishingTriangle_distinguished Λ (ι := ι) f) g
  · exact (S.cone Λ).transportMap_id (chartVanishingTriangle_distinguished Λ (ι := ι) f) K
  · exact (S.cone Λ).transportMap_comp (chartVanishingTriangle_distinguished Λ (ι := ι) f) g h

set_option maxHeartbeats 1000000 in
/-- The transported action is the third component of a morphism from the pullback of the
vanishing-cycles triangle to itself over `specialFibreAction` and `nearbyCyclesAction`. -/
theorem toMaps_act_triangle (hS : S.IsEquivariant)
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
        (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
      chartVanishingTriangle Λ f (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧ θ.hom₂ = nearbyCyclesAction Λ f B σ hσ ∧
        θ.hom₃ = S.toMaps.act Λ B σ hσ := by
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := hS.1 Λ B σ hσ
  obtain ⟨θ', hθ'₁, hθ'₂, hθ'₃⟩ := (S.cone Λ).exists_mapTriangle_hom_transportHom
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) (S.cone Λ)
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) θ
  exact ⟨θ', hθ'₁.trans hθ₁, hθ'₂.trans hθ₂, hθ'₃.trans (congrArg _ hθ₃)⟩

set_option maxHeartbeats 1000000 in
/-- The unit law of the transported action: if `s_τ = 𝟙` and the action of `τ` on the cone is
`L(s_τ)^* ≅ L(𝟙)^* ≅ 𝟭`, then so is the transported action of `τ`. -/
theorem toMaps_act_eq_of_eq_id
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    {τ : Gal(endGenericClosure k/endField k)} (hτ : (strictRingGalois τ).comp ι = ι)
    (e : strictChartSpecialGalois f τ hτ = 𝟙 _)
    (he : S.act Λ B τ hτ = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj
          ((S.cone Λ).functor.obj (strictChartPullback Λ ι f B))) e) ≫
        (leftDerivedUpperStarId Λ _).hom.app _) :
    S.toMaps.act Λ B τ hτ = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj
          (vanishingCycles Λ f B)) e) ≫ (leftDerivedUpperStarId Λ _).hom.app _ :=
  transportHom_leftDerivedUpperStarId Λ (S.cone Λ) (chartVanishingTriangle_distinguished Λ (ι := ι) f) e
    (strictChartPullback Λ ι f B) _ he

set_option maxHeartbeats 1000000 in
/-- The composition law of the transported action, for any natural transformation
`η : L(s_τ)^* ⟶ L(s_σ')^* ⋙ L(s_σ)^*`: if the action of `τ` on the cone is
`η ≫ L(s_σ)^*(action of σ') ≫ action of σ`, then so is the transported action of `τ`. -/
theorem toMaps_act_eq_app_comp_map_comp
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    {σ σ' τ : Gal(endGenericClosure k/endField k)} (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι) (hτ : (strictRingGalois τ).comp ι = ι)
    (η : L((strictChartSpecialGalois f τ hτ)^*⟦Λ⟧) ⟶
      L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧) ⋙ L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧))
    (he : S.act Λ B τ hτ = η.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (S.act Λ B σ' hσ') ≫ S.act Λ B σ hσ) :
    S.toMaps.act Λ B τ hτ = η.app (vanishingCycles Λ f B) ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (S.toMaps.act Λ B σ' hσ') ≫
          S.toMaps.act Λ B σ hσ :=
  (S.cone Λ).transportHom_eq_app_comp_map_comp
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) (S.cone Λ)
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) (S.cone Λ)
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) η _ _ _ he

set_option maxHeartbeats 1000000 in
/-- The transported action of `1` is `L(s_1)^* = L(𝟙)^* ≅ 𝟭`. -/
theorem toMaps_act_one (hS : S.IsEquivariant)
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι) :
    ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
      S.toMaps.act Λ B 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj
          (vanishingCycles Λ f B)) e) ≫ (leftDerivedUpperStarId Λ _).hom.app _ := by
  obtain ⟨e, he⟩ := hS.2.1 Λ B h1
  exact ⟨e, S.toMaps_act_eq_of_eq_id Λ B h1 e he⟩

set_option maxHeartbeats 1000000 in
/-- The transported maps are an action on the vanishing cycles of every `B`. -/
theorem toMaps_isVanishingCyclesAction (hS : S.IsEquivariant)
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    IsVanishingCyclesAction Λ f B (S.toMaps.act Λ B) := by
  refine ⟨S.toMaps_act_triangle hS Λ B, S.toMaps_act_one hS Λ B, ?_⟩
  intro σ σ' hσ hσ' hσσ'
  obtain ⟨e, he⟩ := hS.2.2.1 Λ B σ σ' _ hσ hσ' hσσ' rfl
  refine ⟨e, ?_⟩
  generalize_app leftDerivedUpperStarCompOfEq => ε hε
  revert he
  generalize_app leftDerivedUpperStarCompOfEq => ε' hε'
  intro he
  have hεε' : ε' = ε := hε'.symm.trans hε
  subst hεε'
  exact S.toMaps_act_eq_app_comp_map_comp Λ B hσ hσ' hσσ' ε'.hom he

set_option maxHeartbeats 1000000 in
/-- The transported action is natural in `B`. -/
theorem toMaps_act_naturality (hS : S.IsEquivariant)
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {B B' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))} (g : B ⟶ B')
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        (S.toMaps.map Λ (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) ≫ S.toMaps.act Λ B' σ hσ =
      S.toMaps.act Λ B σ hσ ≫ S.toMaps.map Λ (L((strictChartProjection ι f)^*⟦Λ⟧).map g) :=
  (S.cone Λ).transportHom_naturality (chartVanishingTriangle_distinguished Λ (ι := ι) f)
    (S.cone Λ) (chartVanishingTriangle_distinguished Λ (ι := ι) f) _ _ _ _ _ (hS.2.2.2 Λ g σ hσ)

/-- The transported action is an arithmetic action, natural in `B`. -/
theorem toMaps_isEquivariant (hS : S.IsEquivariant) : S.toMaps.IsEquivariant :=
  ⟨fun Λ _ _ B => S.toMaps_isVanishingCyclesAction hS Λ B,
    fun Λ _ _ _ _ g σ hσ => S.toMaps_act_naturality hS Λ g σ hσ⟩

set_option maxHeartbeats 1000000 in
/-- The transported coefficient comparison is the third component of a morphism of
vanishing-cycles triangles over the pullback isomorphism and the coefficient comparison of
nearby cycles. -/
theorem toMaps_coeff_triangle (hS : S.IsCoefficientCompatible)
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))) :
    ∃ θ : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
        (chartVanishingTriangle Λ f K) ⟶ chartVanishingTriangle Λ' f
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K),
      θ.hom₁ = (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K ∧
        θ.hom₂ = chartNearbyCyclesCoefficientMap f a K ∧ θ.hom₃ = S.toMaps.coeff a K := by
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := hS.1 a K
  obtain ⟨θ', hθ'₁, hθ'₂, hθ'₃⟩ := (S.cone Λ).exists_mapTriangle_hom_transportHom
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) (S.cone Λ')
    (chartVanishingTriangle_distinguished Λ' (ι := ι) f)
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))) θ
  exact ⟨θ', hθ'₁.trans hθ₁, hθ'₂.trans hθ₂, hθ'₃.trans (congrArg _ hθ₃)⟩

set_option maxHeartbeats 1000000 in
/-- The transported coefficient comparison is invertible when that of nearby cycles is. -/
theorem toMaps_isIso_coeff (hS : S.IsCoefficientCompatible)
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f))))
    (hK : IsIso (chartNearbyCyclesCoefficientMap f a K)) : IsIso (S.toMaps.coeff a K) := by
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := hS.1 a K
  have hi : IsIso ((derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K) :=
    Iso.isIso_hom ((derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).app K)
  have h₁ : IsIso θ.hom₁ := by
    rw [hθ₁]
    exact hi
  have h₂ : IsIso θ.hom₂ := by
    rw [hθ₂]
    exact hK
  have h₃ : IsIso (S.coeff a K) := by
    have h := isIso₃_of_isIso₁₂ θ
      ((L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map_distinguished _
        ((S.cone Λ).triangle_distinguished K))
      ((S.cone Λ').triangle_distinguished _) h₁ h₂
    rw [hθ₃] at h
    exact h
  exact (S.cone Λ).isIso_transportHom (chartVanishingTriangle_distinguished Λ (ι := ι) f) (S.cone Λ')
    (chartVanishingTriangle_distinguished Λ' (ι := ι) f) _ (S.coeff a K)

set_option maxHeartbeats 1000000 in
/-- The transported coefficient comparison is natural in `K`. -/
theorem toMaps_coeff_naturality (hS : S.IsCoefficientCompatible)
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.toMaps.map Λ g) ≫
        S.toMaps.coeff a K' =
      S.toMaps.coeff a K ≫
        S.toMaps.map Λ' ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).map g) :=
  (S.cone Λ).transportHom_naturality (chartVanishingTriangle_distinguished Λ (ι := ι) f)
    (S.cone Λ') (chartVanishingTriangle_distinguished Λ' (ι := ι) f) _ _ _ _ _ (hS.2.1 a g)

set_option maxHeartbeats 1000000 in
/-- The transported coefficient comparison intertwines the transported actions. -/
theorem toMaps_coeff_act (hS : S.IsCoefficientCompatible)
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (S.toMaps.act Λ B σ hσ) ≫
        S.toMaps.coeff a (strictChartPullback Λ ι f B) ≫ S.toMaps.map Λ'
        ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B) =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
          (vanishingCycles Λ f B) ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map
          (S.toMaps.coeff a (strictChartPullback Λ ι f B) ≫
            S.toMaps.map Λ'
              ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B)) ≫
        S.toMaps.act Λ' ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ :=
  (S.cone Λ).map_transportHom_comp_transportHom_comp_transportMap
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) (S.cone Λ')
    (chartVanishingTriangle_distinguished Λ' (ι := ι) f) _ _ _
    (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom _ _ _ _
    (hS.2.2.1 a B σ hσ)

set_option maxHeartbeats 1000000 in
/-- The transported coefficient comparisons are transitive for composite coefficient changes. -/
theorem toMaps_coeff_trans (hS : S.IsCoefficientCompatible)
    {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
    (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
    (hc : a ≫ b = c) (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))) :
    S.toMaps.coeff c K ≫
        S.toMaps.map Λ'' ((coefficientChangeCompIso a b c hc (strictChart ι f)).hom.app K) =
      (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom.app
          (chartVanishingCycles Λ f K) ≫
        (L(Mod.extendScalars (coefficientMap b (strictChartSpecial ι f)))).map
          (S.toMaps.coeff a K) ≫
        S.toMaps.coeff b ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) :=
  (S.cone Λ).transportHom_comp_transportMap_eq_app_comp_map_comp
    (chartVanishingTriangle_distinguished Λ (ι := ι) f) (S.cone Λ')
    (chartVanishingTriangle_distinguished Λ' (ι := ι) f) (S.cone Λ'')
    (chartVanishingTriangle_distinguished Λ'' (ι := ι) f)
    (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom _ _ _ _
    (hS.2.2.2 a b c hc K)

/-- The transported coefficient comparisons satisfy
`VanishingCyclesMaps.IsCoefficientCompatible`. -/
theorem toMaps_isCoefficientCompatible (hS : S.IsCoefficientCompatible) :
    S.toMaps.IsCoefficientCompatible :=
  ⟨@fun _ _ _ _ _ _ a _ K => S.toMaps_coeff_triangle hS a K,
    @fun _ _ _ _ _ _ a _ K hK => S.toMaps_isIso_coeff hS a K hK,
    @fun _ _ _ _ _ _ a _ _ _ g => S.toMaps_coeff_naturality hS a g,
    @fun _ _ _ _ _ _ a _ B σ hσ => S.toMaps_coeff_act hS a B σ hσ,
    @fun _ _ _ _ _ _ _ _ _ a _ b _ c _ hc K => S.toMaps_coeff_trans hS a b c hc K⟩

end VanishingCyclesConeSystem

end Transport

/-- **Maps on the vanishing cycles from functorial cones**: functorial cones of specialization
with an action and coefficient comparisons satisfying their relations give maps on the chosen
vanishing cycles satisfying `VanishingCyclesMaps.IsFunctorial`,
`VanishingCyclesMaps.IsEquivariant` and `VanishingCyclesMaps.IsCoefficientCompatible`. -/
theorem vanishingCyclesMapsReduction : VanishingCyclesMapsReductionStatement.{u} := by
  intro hcone k _ A _ ι X f
  obtain ⟨S, hS₁, hS₂⟩ := hcone k A ι X f
  exact ⟨S.toMaps, S.toMaps_isFunctorial, S.toMaps_isEquivariant hS₁,
    S.toMaps_isCoefficientCompatible hS₂⟩

end Langlands.Henniart.Laumon
