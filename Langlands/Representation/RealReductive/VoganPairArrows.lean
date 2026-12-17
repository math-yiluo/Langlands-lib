import Langlands.Representation.Archimedean.GKModuleTransport
import Langlands.Representation.RealReductive.VoganSummandComparison
import Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter

/-! # Pair module maps and change of the test universe -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z t u' v'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

/-- The linear space of simultaneous intertwiners for the two actions. -/
def arrows (X : ModuleRep.{u,v,w} P) (Y : ModuleRep.{u,v,z} P) :
    Submodule ℂ (X.Space →ₗ[ℂ] Y.Space) where
  carrier := {f | X.Intertwines Y f}
  zero_mem' := ⟨fun _ _ => (map_zero _).symm,fun _ _ => (map_zero _).symm⟩
  add_mem' {f g} hf hg := by
    constructor
    · intro k x
      rw [LinearMap.add_apply,hf.1,hg.1,LinearMap.add_apply,map_add]
    · intro a x
      rw [LinearMap.add_apply,hf.2,hg.2,LinearMap.add_apply,map_add]
  smul_mem' c f hf := by
    constructor
    · intro k x
      rw [LinearMap.smul_apply,hf.1,LinearMap.smul_apply,map_smul]
    · intro a x
      rw [LinearMap.smul_apply,hf.2,LinearMap.smul_apply,map_smul]

variable {X : ModuleRep.{u,v,w} P} {Y : ModuleRep.{u,v,z} P} {Z : ModuleRep.{u,v,t} P}

theorem arrows.intertwines (f : X.arrows Y) : X.Intertwines Y f.val := f.property

/-- Postcomposition by a fixed intertwiner. -/
def Intertwines.post {g : Y.Space →ₗ[ℂ] Z.Space} (hg : Y.Intertwines Z g)
    (X : ModuleRep.{u,v,w} P) : X.arrows Y →ₗ[ℂ] X.arrows Z where
  toFun f := ⟨g.comp f.val,hg.comp_map (arrows.intertwines f)⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)

/-- Precomposition by a fixed intertwiner. -/
def Intertwines.pre {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.Intertwines Y f)
    (Z : ModuleRep.{u,v,t} P) : Y.arrows Z →ₗ[ℂ] X.arrows Z where
  toFun g := ⟨g.val.comp f,(arrows.intertwines g).comp_map hf⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport of a pair module to the lifted vector space. -/
abbrev raise (X : ModuleRep.{u,v,w} P) : ModuleRep.{u,v,max w z} P where
  Space := ULift.{z} X.Space
  groupAction := Langlands.Clifford.transportRep ULift.moduleEquiv.symm X.groupAction
  lieAction := transportLie ULift.moduleEquiv.symm X.lieAction
  isGKModule := isGKModule_transport P X.isGKModule ULift.moduleEquiv.symm

theorem raise_down (X : ModuleRep.{u,v,w} P) :
    (raise.{u,v,w,z} X).Intertwines X ULift.moduleEquiv.toLinearMap :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem raise_up (X : ModuleRep.{u,v,w} P) :
    X.Intertwines (raise.{u,v,w,z} X) ULift.moduleEquiv.symm.toLinearMap :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- Injectivity also gives extension across injections between smaller modules. -/
theorem IsInjective.extendSmall {I : ModuleRep.{u,v,max w z} P} (hi : I.IsInjective)
    {A B : ModuleRep.{u,v,w} P} {i : A.Space →ₗ[ℂ] B.Space} {f : A.Space →ₗ[ℂ] I.Space}
    (h : A.Intertwines B i) (hinj : Function.Injective i) (hf : A.Intertwines I f) :
    ∃ g : B.Space →ₗ[ℂ] I.Space, B.Intertwines I g ∧ g.comp i = f := by
  have h' := (raise_up.{u,v,w,z} B).comp_map (h.comp_map (raise_down.{u,v,w,z} A))
  obtain ⟨g,hg,he⟩ := hi _ _ _ _ h'
    (ULift.moduleEquiv.symm.injective.comp (hinj.comp ULift.moduleEquiv.injective))
    (hf.comp_map (raise_down.{u,v,w,z} A))
  exact ⟨_,hg.comp_map (raise_up.{u,v,w,z} B),LinearMap.ext fun x => LinearMap.congr_fun he (ULift.up x)⟩

variable {i : P.RelativePairHom Q} {I : ModuleRep.{u,v,max w z} P}
  {J : ModuleRep.{u',v',max w z} Q} {c : J.Space →ₗ[ℂ] I.Space}
  (h : IsRightAdjointValue i I J c) (T : ModuleRep.{u',v',w} Q)

/-- The linear adjunction on Hom spaces for a test of possibly smaller universe. -/
def IsRightAdjointValue.arrowEquiv : T.arrows J ≃ₗ[ℂ] (T.restrictAlong i h.1).arrows I := by
  have hc : (J.restrictAlong i h.1).Intertwines I c := ⟨h.2.1,h.2.2.1⟩
  let p : T.arrows J →ₗ[ℂ] (T.restrictAlong i h.1).arrows I :=
    { toFun := fun f => ⟨c.comp f.val,hc.comp_map (X := T.restrictAlong i h.1)
        ⟨fun k => (arrows.intertwines f).1 (i.groupHom k),
         fun a => (arrows.intertwines f).2 (i.lieHom a)⟩⟩
      map_add' := fun _ _ => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (LinearMap.comp_smul _ _ _) }
  refine LinearEquiv.ofBijective p ⟨?_,?_⟩
  · intro f g he
    have eq : c.comp f.val = c.comp g.val := congrArg Subtype.val he
    have ht := h.intertwiner_ext ((arrows.intertwines f).comp_map (raise_down.{u',v',w,z} T))
      ((arrows.intertwines g).comp_map (raise_down.{u',v',w,z} T))
      (by rw [← LinearMap.comp_assoc,← LinearMap.comp_assoc,eq])
    exact Subtype.ext (LinearMap.ext fun x => LinearMap.congr_fun ht (ULift.up x))
  · intro f
    have hf := arrows.intertwines f
    obtain ⟨g,⟨hg,he⟩,_⟩ := h.2.2.2 (raise.{u',v',w,z} T) (f.val.comp ULift.moduleEquiv.toLinearMap)
      (fun k x => hf.1 k x.down) (fun a x => hf.2 a x.down)
    exact ⟨⟨_,hg.comp_map (raise_up.{u',v',w,z} T)⟩,
      Subtype.ext (LinearMap.ext fun x => LinearMap.congr_fun he (ULift.up x))⟩

theorem IsRightAdjointValue.arrowEquiv_apply (f : T.arrows J) :
    (h.arrowEquiv T f).val = c.comp f.val := rfl

end Langlands.Archimedean.HarishChandraPair.ModuleRep
