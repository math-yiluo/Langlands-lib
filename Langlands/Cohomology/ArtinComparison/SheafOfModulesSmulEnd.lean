import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-! # Multiplication by a scalar over a terminal object on sheaves of modules -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe v v₁ v₂ u₁ u₂ u

namespace Langlands.Cohomology.ArtinComparison

section SmulEnd

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{u}}
  {T : Cᵒᵖ} (hT : IsInitial T) (hS : ∀ (Y : Cᵒᵖ) (r s : S.obj.obj Y), r * s = s * r)

/-- Multiplication by a section `a` of `S` over a terminal object of `C`, as an endomorphism of
a sheaf of modules `M`: on sections over `Y` it is `m ↦ a|_Y • m`. It is linear because the rings
of sections of `S` are commutative. -/
def smulEnd (M : SheafOfModules.{v} S) (a : S.obj.obj T) : M ⟶ M where
  val :=
    { app := fun Y => ModuleCat.ofHom
        { toFun := fun m => S.obj.map (hT.to Y) a • m
          map_add' := fun m m' => smul_add _ m m'
          map_smul' := fun r m => by
            change S.obj.map (hT.to Y) a • r • m = r • S.obj.map (hT.to Y) a • m
            rw [smul_smul, smul_smul, hS] }
      naturality := fun {Y Z} f => by
        refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
        change S.obj.map (hT.to Z) a • M.val.map f m = M.val.map f (S.obj.map (hT.to Y) a • m)
        rw [PresheafOfModules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          hT.hom_ext (hT.to Y ≫ f) (hT.to Z)] }

theorem smulEnd_val_app (M : SheafOfModules.{v} S) (a : S.obj.obj T) (Y : Cᵒᵖ)
    (m : M.val.obj Y) : (smulEnd hT hS M a).val.app Y m = S.obj.map (hT.to Y) a • m :=
  rfl

/-- Multiplication by a scalar commutes with every morphism of sheaves of modules. -/
theorem smulEnd_comp {M N : SheafOfModules.{v} S} (f : M ⟶ N) (a : S.obj.obj T) :
    smulEnd hT hS M a ≫ f = f ≫ smulEnd hT hS N a := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun Y => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  exact (f.val.app Y).hom.map_smul (S.obj.map (hT.to Y) a) m

/-- Multiplication by `a` vanishes exactly when every restriction of `a` kills every section. -/
theorem smulEnd_eq_zero_iff (M : SheafOfModules.{v} S) (a : S.obj.obj T) :
    smulEnd hT hS M a = 0 ↔ ∀ (Y : Cᵒᵖ) (m : M.val.obj Y), S.obj.map (hT.to Y) a • m = 0 := by
  constructor
  · intro h Y m
    exact congrArg (fun f : M ⟶ M => f.val.app Y m) h
  · intro h
    apply SheafOfModules.hom_ext
    exact PresheafOfModules.hom_ext fun Y => ModuleCat.hom_ext (LinearMap.ext fun m => h Y m)

/-- Vanishing of multiplication by a scalar is invariant under isomorphism of modules. -/
theorem smulEnd_eq_zero_of_iso {M N : SheafOfModules.{v} S} (e : M ≅ N) (a : S.obj.obj T)
    (h : smulEnd hT hS M a = 0) : smulEnd hT hS N a = 0 := by
  rw [← e.inv_hom_id_assoc (smulEnd hT hS N a), ← smulEnd_comp, h, zero_comp, comp_zero]

end SmulEnd

section Pullback

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  {T : Cᵒᵖ} (hT : IsInitial T) {T' : Dᵒᵖ} (hT' : IsInitial T')
  (hS : ∀ (Y : Cᵒᵖ) (r s : S.obj.obj Y), r * s = s * r)
  (hR : ∀ (Y : Dᵒᵖ) (r s : R.obj.obj Y), r * s = s * r)
  (a : S.obj.obj T) (b : R.obj.obj T')
  (hab : ∀ Y : Cᵒᵖ, R.obj.map (hT'.to (op (F.obj Y.unop))) b =
    ψ.hom.app Y (S.obj.map (hT.to Y) a))

include hab in
/-- Direct image sends multiplication by `b` to multiplication by `a`, when `b` restricts to the
image of `a` on every object. -/
theorem pushforward_map_smulEnd (N : SheafOfModules.{v} R) :
    (pushforward.{v} ψ).map (smulEnd hT' hR N b) =
      smulEnd hT hS ((pushforward.{v} ψ).obj N) a := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun Y => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  let m' : N.val.obj (op (F.obj Y.unop)) := m
  let c : R.obj.obj (op (F.obj Y.unop)) := ψ.hom.app Y (S.obj.map (hT.to Y) a)
  change R.obj.map (hT'.to (op (F.obj Y.unop))) b • m' = c • m'
  exact congrArg (· • m') (hab Y)

include hab in
/-- Pullback of sheaves of modules sends multiplication by `a` to multiplication by `b`, when `b`
restricts to the image of `a` on every object. -/
theorem pullback_map_smulEnd [(pushforward.{v} ψ).IsRightAdjoint] (M : SheafOfModules.{v} S) :
    (pullback.{v} ψ).map (smulEnd hT hS M a) = smulEnd hT' hR ((pullback.{v} ψ).obj M) b := by
  apply ((pullbackPushforwardAdjunction.{v} ψ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    pushforward_map_smulEnd ψ hT hT' hS hR a b hab]
  exact ((pullbackPushforwardAdjunction.{v} ψ).unit.naturality (smulEnd hT hS M a)).symm.trans
    (smulEnd_comp hT hS ((pullbackPushforwardAdjunction.{v} ψ).unit.app M) a)

include hab in
/-- If `a` annihilates a module, its image `b` annihilates the pullback. -/
theorem pullback_smulEnd_eq_zero [(pushforward.{v} ψ).IsRightAdjoint] (M : SheafOfModules.{v} S)
    (h : smulEnd hT hS M a = 0) : smulEnd hT' hR ((pullback.{v} ψ).obj M) b = 0 := by
  rw [← pullback_map_smulEnd ψ hT hT' hS hR a b hab, h, Functor.map_zero]

end Pullback

end Langlands.Cohomology.ArtinComparison
