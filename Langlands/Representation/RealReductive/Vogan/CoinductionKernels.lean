import Langlands.Representation.RealReductive.Vogan.CoinductionInStages
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

/-! # Kernels of counit-compatible maps of Harish-Chandra modules -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

open Langlands.Automorphic
open private isGKModule_restrict from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v u' v' w

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

namespace ModuleRep

theorem Intertwines.comp {X Y Z : ModuleRep.{u, v, w} P}
    {f : X.Space →ₗ[ℂ] Y.Space} {g : Y.Space →ₗ[ℂ] Z.Space}
    (hg : Y.Intertwines Z g) (hf : X.Intertwines Y f) : X.Intertwines Z (g.comp f) :=
  ⟨fun k x => (congrArg g (hf.1 k x)).trans (hg.1 k (f x)),
    fun a x => (congrArg g (hf.2 a x)).trans (hg.2 a (f x))⟩

theorem intertwines_zero (X Y : ModuleRep.{u, v, w} P) :
    X.Intertwines Y (0 : X.Space →ₗ[ℂ] Y.Space) :=
  ⟨fun k x => by simp, fun a x => by simp⟩

private theorem ker_stable {X Y : ModuleRep.{u, v, w} P} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) : PlaceComponent.IsStable X.groupAction X.lieAction (LinearMap.ker f) := by
  constructor
  · intro k x hx
    change f (X.groupAction k x) = 0
    rw [hf.1 k x, LinearMap.mem_ker.mp hx, map_zero]
  · intro a x hx
    change f (X.lieAction a x) = 0
    rw [hf.2 a x, LinearMap.mem_ker.mp hx, map_zero]

/-- The kernel of an intertwiner carries the restricted pair action. -/
abbrev kerModule {X Y : ModuleRep.{u, v, w} P} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) : ModuleRep.{u, v, w} P where
  Space := LinearMap.ker f
  groupAction := PlaceComponent.restrictCompact (ker_stable hf)
  lieAction := PlaceComponent.restrictLie (ker_stable hf)
  isGKModule := isGKModule_restrict P (ker_stable hf) X.isGKModule

theorem kerModule_inclusion {X Y : ModuleRep.{u, v, w} P} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) : (kerModule hf).Intertwines X (LinearMap.ker f).subtype :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The restriction of a counit to the kernels when its square commutes. -/
def kernelCounit
    {X₀ X₁ : ModuleRep.{u, v, w} P} {Y₀ Y₁ : ModuleRep.{u', v', w} Q}
    {f : X₀.Space →ₗ[ℂ] X₁.Space} {g : Y₀.Space →ₗ[ℂ] Y₁.Space}
    (ε₀ : Y₀.Space →ₗ[ℂ] X₀.Space) {ε₁ : Y₁.Space →ₗ[ℂ] X₁.Space}
    (hε : ε₁.comp g = f.comp ε₀) :
    LinearMap.ker g →ₗ[ℂ] LinearMap.ker f :=
  (ε₀.comp (LinearMap.ker g).subtype).codRestrict _ (fun x => by
    change (f.comp ε₀) x = 0
    rw [← hε, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero])

end ModuleRep

/-- A commuting square between right adjoint values restricts to a
right adjoint value on the kernels. -/
def CoinductionKernelsStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    (K' : Type u') [Group K'] [TopologicalSpace K'] (L' : Type v') [LieRing L'] [LieAlgebra ℂ L']
    (P : HarishChandraPair K L) (Q : HarishChandraPair K' L') (i : P.RelativePairHom Q)
    (X₀ X₁ : ModuleRep.{u, v, w} P) (Y₀ Y₁ : ModuleRep.{u', v', w} Q)
    (f : X₀.Space →ₗ[ℂ] X₁.Space) (g : Y₀.Space →ₗ[ℂ] Y₁.Space)
    (ε₀ : Y₀.Space →ₗ[ℂ] X₀.Space) (ε₁ : Y₁.Space →ₗ[ℂ] X₁.Space)
    (hf : X₀.Intertwines X₁ f) (hg : Y₀.Intertwines Y₁ g) (hε : ε₁.comp g = f.comp ε₀),
    ModuleRep.IsRightAdjointValue i X₀ Y₀ ε₀ → ModuleRep.IsRightAdjointValue i X₁ Y₁ ε₁ →
      ModuleRep.IsRightAdjointValue i (ModuleRep.kerModule hf) (ModuleRep.kerModule hg)
        (ModuleRep.kernelCounit ε₀ hε)

theorem coinductionKernels : CoinductionKernelsStatement.{u, v, u', v', w} := by
  intro K _ _ L _ _ K' _ _ L' _ _ P Q i X₀ X₁ Y₀ Y₁ f g ε₀ ε₁ hf hg hε h₀ h₁
  let c := ModuleRep.kernelCounit ε₀ hε
  refine ⟨h₀.1, ?_, ?_, ?_⟩
  · intro k x
    exact Subtype.ext (h₀.2.1 k x)
  · intro a x
    exact Subtype.ext (h₀.2.2.1 a x)
  · intro T a haK haL
    let b := (LinearMap.ker f).subtype.comp a
    have hbK k x : b (T.groupAction (i.groupHom k) x) = X₀.groupAction k (b x) :=
      congrArg Subtype.val (haK k x)
    have hbL t x : b (T.lieAction (i.lieHom t) x) = X₀.lieAction t (b x) :=
      congrArg Subtype.val (haL t x)
    obtain ⟨l, ⟨hl, hεl⟩, hUniq⟩ := h₀.2.2.2 T b hbK hbL
    have hlKer (v : T.Space) : l v ∈ LinearMap.ker g := by
      obtain ⟨z, _, hZero⟩ := h₁.2.2.2 T (0 : T.Space →ₗ[ℂ] X₁.Space)
        (by simp) (by simp)
      have hεgl : ε₁.comp (g.comp l) = 0 := by
        rw [← LinearMap.comp_assoc, hε, LinearMap.comp_assoc, hεl]
        ext v
        exact (a v).property
      have heq : g.comp l = (0 : T.Space →ₗ[ℂ] Y₁.Space) :=
        (hZero _ ⟨hg.comp hl, hεgl⟩).trans
          (hZero _ ⟨ModuleRep.intertwines_zero T Y₁, LinearMap.comp_zero ε₁⟩).symm
      exact LinearMap.congr_fun heq v
    let l' : T.Space →ₗ[ℂ] (ModuleRep.kerModule hg).Space := l.codRestrict _ hlKer
    have hl' : T.Intertwines (ModuleRep.kerModule hg) l' :=
      ⟨fun k v => Subtype.ext (hl.1 k v), fun t v => Subtype.ext (hl.2 t v)⟩
    have hFact : c.comp l' = a := by
      apply LinearMap.ext
      intro v
      exact Subtype.ext (LinearMap.congr_fun hεl v)
    refine ⟨l', ⟨hl', hFact⟩, ?_⟩
    intro r hr
    have hr' : T.Intertwines Y₀ ((LinearMap.ker g).subtype.comp r) :=
      (ModuleRep.kerModule_inclusion hg).comp hr.1
    have hrFact : ε₀.comp ((LinearMap.ker g).subtype.comp r) = b := by
      ext v
      exact congrArg Subtype.val (LinearMap.congr_fun hr.2 v)
    have hEq := hUniq _ ⟨hr', hrFact⟩
    exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hEq v)

#check CoinductionKernelsStatement

end Langlands.Archimedean.HarishChandraPair
