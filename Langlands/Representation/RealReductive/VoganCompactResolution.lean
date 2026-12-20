import Langlands.Representation.RealReductive.VoganCompactFiltration
import Langlands.Representation.RealReductive.VoganBottomMultiplicity

/-! # Exactness and the compact relative resolution -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w

section
variable {V : Type u} [AddCommGroup V] [Module ℂ V] (D : Module.End ℂ V)
  (B Z : Submodule ℂ V) (hBZ : B ≤ Z)

private def ActsTrivially (f : Module.End ℂ V) : Prop :=
  (∀ g : Module.End ℂ V, (∀ x, g (D x) = D (g x)) → ∀ x, f (g x) = g (f x)) ∧
    ∀ x ∈ Z, f x - x ∈ B

include hBZ in
private theorem actsTrivially_comp {f g : Module.End ℂ V}
    (hf : ActsTrivially D B Z f) (hg : ActsTrivially D B Z g) :
    ActsTrivially D B Z (f.comp g) := by
  constructor
  · intro a ha x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hg.1 a ha,hf.1 a ha]
  intro x hx
  have hx' : g x ∈ Z := by simpa using Z.add_mem (hBZ (hg.2 x hx)) hx
  rw [LinearMap.comp_apply,← sub_add_sub_cancel (f (g x)) (g x) x]
  exact B.add_mem (hf.2 _ hx') (hg.2 _ hx)

private def killed (hBZ : B ≤ Z) : Submodule ℂ V where
  carrier := {x | ∃ f : Module.End ℂ V, ActsTrivially D B Z f ∧ f x = 0}
  zero_mem' := ⟨LinearMap.id,⟨fun _ _ _ => rfl,fun x _ => by simp⟩,rfl⟩
  add_mem' := by
    rintro x y ⟨f,hf,hx⟩ ⟨g,hg,hy⟩
    refine ⟨f.comp g,actsTrivially_comp D B Z hBZ hf hg,?_⟩
    rw [map_add,LinearMap.comp_apply,LinearMap.comp_apply,hf.1 g (hg.1 D (fun _ => rfl)),
      hx,hy,map_zero,map_zero,add_zero]
  smul_mem' := by
    rintro c x ⟨f,hf,hx⟩
    exact ⟨f,hf,by rw [map_smul,hx,smul_zero]⟩

include hBZ in
private theorem exact_of_shift (hD : ∀ x ∈ Z, D x ∈ B)
    (h : ∀ M : Submodule ℂ V, (∀ x : V, ∀ k : ℕ, D x - (k+1 : ℂ) • x ∈ M → x ∈ M) →
      M = ⊤) : B = Z := by
  have htop : killed D B Z hBZ = ⊤ := by
    apply h
    rintro x k ⟨f,hf,hx⟩
    let c : ℂ := (k+1 : ℂ)⁻¹
    let g : Module.End ℂ V := LinearMap.id - c • D
    have hg : ActsTrivially D B Z g := by
      constructor
      · intro a ha y
        change a y - c • D (a y) = a (y - c • D y)
        rw [map_sub,map_smul,ha]
      · intro y hy
        change y - c • D y - y ∈ B
        rw [sub_right_comm,sub_self,zero_sub]
        exact B.neg_mem (B.smul_mem c (hD y hy))
    refine ⟨f.comp g,actsTrivially_comp D B Z hBZ hf hg,?_⟩
    have hc : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have he : g x = -(c • (D x - (k+1 : ℂ) • x)) := by
      change x - c • D x = _
      rw [smul_sub,smul_smul,show c * (k+1 : ℂ) = 1 from inv_mul_cancel₀ hc,one_smul,neg_sub]
    rw [LinearMap.comp_apply,he,map_neg,map_smul,hx,smul_zero,neg_zero]
  apply le_antisymm hBZ
  intro x hx
  obtain ⟨f,hf,hx'⟩ := (show x ∈ killed D B Z hBZ by rw [htop]; exact Submodule.mem_top)
  simpa [hx'] using B.neg_mem (hf.2 x hx)

end

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
  (τ : VoganCompactType.{u,v,0} R)

theorem compactExact_succ (n : ℕ) :
    LinearMap.range (Q.compactBoundary τ (n+1)).val = LinearMap.ker (Q.compactBoundary τ n).val := by
  obtain ⟨J⟩ := Q.exists_compactJet
  refine exact_of_shift (J.euler τ n 1) _ _ (LinearMap.range_le_ker_iff.mpr
    (Q.compactBoundary_square τ n)) ?_ (J.eq_top_of_shiftClosed τ n)
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [J.euler_apply,hx,map_zero,add_zero]
  exact LinearMap.mem_range_self _ _

/-- The compact relative resolution of the restricted projective test object. -/
def compactResolution : CompactResolution.{u,v,w} Q τ where
  complex := {
    term := Q.compactTerm τ
    d := fun n => (Q.compactBoundary τ n).val
    hd := fun n => arrows.intertwines (Q.compactBoundary τ n)
    aug := (Q.compactAug τ).val
    haug := arrows.intertwines (Q.compactAug τ)
    surj := Q.compactAug_surjective τ
    exact_zero := Q.compactExact_zero τ
    exact_succ := Q.compactExact_succ τ }
  projective := Q.compactTerm_projective τ
  cochains := Q.compactTermEquiv τ

end Langlands.RealReductive.VoganThetaParabolic

namespace Langlands.RealReductive
universe u v w
open Langlands.Archimedean.HarishChandraPair ModuleRep VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
theorem VoganCharacterData.HasThetaStableData.refined_of_bottom_existence
    (h : γ.HasThetaStableData Q P δ ν)
    (ht : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group,
      γ.IsFineCompactLabel Q P δ ν μ → ∃ τ, Q.HasCompactBottom μ τ) :
    γ.IsRefinedStandardDecomposition (VoganCharacterData.HasThetaStableData.coveredFamily.{u,v,w} h).total
      (VoganCharacterData.HasThetaStableData.coveredFamily.{u,v,w} h).pieces :=
  h.refined_of_compactResolution ht (fun τ => ⟨Q.compactResolution τ⟩)

end Langlands.RealReductive
