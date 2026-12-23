import Langlands.Representation.RealReductive.VoganCutDenominator
import Langlands.Representation.RealReductive.VoganWallTrace

/-! # The inducing line of a polarization -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData
open Langlands.Archimedean HarishChandraPair RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R) {S : Set (Module.Dual ℂ γ.cartan.complexLie)}
  (h : γ.rootArrangement.Chamber S)
local notation "C" => γ.cartan
local notation "T" => γ.cartan.compactSubgroup
local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "B" => γ.chamberCut h
local notation "N" => γ.cartan.rootSum S

theorem exists_cartan_part (x : (B).lie) : ∃ H : (C).complexLie, x.val - H.val ∈ N := by
  have hx : x.val ∈ (C).rootSum (insert 0 S) := x.2
  rw [(C).rootSum_zero_insert] at hx
  obtain ⟨H,hH,y,hy,he⟩ := Submodule.mem_sup.mp hx
  refine ⟨⟨H,hH⟩,?_⟩
  change x.val - H ∈ N
  rwa [← he,add_sub_cancel_left]

include h in
theorem unique_cartan_part {x : R.complexLieAlgebra} {H J : (C).complexLie}
    (hh : x - H.val ∈ N) (hj : x - J.val ∈ N) : H = J := by
  have hn : (0 : W) ∉ S := fun ha => (show (C).IsRoot 0 from h.subset ha).1 rfl
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp ((C).disjoint_sum_of_not_mem hn)
  · rw [(C).rootSpace_zero]; exact (C).complexLie.sub_mem H.2 J.2
  · simpa only [sub_sub_sub_cancel_left] using (N).sub_mem hj hh

/-- Projection along the positive root spaces. -/
def cartanPart : (B).lie →ₗ[ℂ] (C).complexLie where
  toFun x := (γ.exists_cartan_part h x).choose
  map_add' x y := by
    refine γ.unique_cartan_part h (γ.exists_cartan_part h (x+y)).choose_spec ?_
    change x.val + y.val - (_ + _) ∈ N
    rw [add_sub_add_comm]
    exact (N).add_mem (γ.exists_cartan_part h x).choose_spec (γ.exists_cartan_part h y).choose_spec
  map_smul' c x := by
    refine γ.unique_cartan_part h (γ.exists_cartan_part h (c • x)).choose_spec ?_
    change c • x.val - c • _ ∈ N
    rw [← smul_sub]
    exact (N).smul_mem c (γ.exists_cartan_part h x).choose_spec

theorem sub_cartanPart_mem (x : (B).lie) : x.val - (γ.cartanPart h x).val ∈ N :=
  (γ.exists_cartan_part h x).choose_spec

theorem cartanPart_eq (x : (B).lie) {H : (C).complexLie} (hx : x.val - H.val ∈ N) :
    γ.cartanPart h x = H := γ.unique_cartan_part h (γ.sub_cartanPart_mem h x) hx

theorem cartanPart_cartan (H : (C).complexLie) : γ.cartanPart h ((B).cartan H) = H := by
  apply γ.cartanPart_eq
  change H.val - H.val ∈ N
  rw [sub_self]; exact Submodule.zero_mem _

theorem cartanPart_zero (x : (B).lie) (hx : x.val ∈ N) : γ.cartanPart h x = 0 :=
  γ.cartanPart_eq h x (by change x.val - 0 ∈ N; rwa [sub_zero])

theorem cartanPart_bracket (x y : (B).lie) : γ.cartanPart h ⁅x,y⁆ = 0 := by
  let H := γ.cartanPart h x
  let J := γ.cartanPart h y
  have hz : ⁅H.val,J.val⁆ = 0 := by
    have hj : J.val ∈ (C).rootSpace 0 := by rw [(C).rootSpace_zero]; exact J.2
    exact (hj H).trans (zero_smul ℂ _)
  have hx := (B).lie_mem_positive ((B).cartan_le J.2) (γ.sub_cartanPart_mem h x)
  have hy := (B).lie_mem_positive x.2 (γ.sub_cartanPart_mem h y)
  apply γ.cartanPart_zero
  change ⁅x.val,y.val⁆ ∈ N
  have he : ⁅x.val,y.val⁆ = ⁅x.val,y.val-J.val⁆ - ⁅J.val,x.val-H.val⁆ := by
    rw [lie_sub x.val y.val J.val,lie_sub J.val x.val H.val,← lie_skew J.val H.val,hz,neg_zero,sub_zero,← lie_skew J.val x.val]
    abel
  rw [he]; exact (N).sub_mem hy hx

theorem cartanPart_ad (t : T) (x : (B).lie) : γ.cartanPart h ((B).pair.ad t x) = γ.cartanPart h x := by
  apply γ.cartanPart_eq
  rw [(B).val_ad,pairAdjoint_eq_complexAdjoint]
  have hm := (C).adjoint_rootSum t (γ.sub_cartanPart_mem h x)
  rw [map_sub,(C).adjoint_cartan] at hm
  exact hm

/-- The weight of the inducing line. -/
def polarizationWeight (S : Set W) : W := γ.weight + (C).positiveRho S

/-- Agreement of the compact character and the shifted weight on tangent curves. -/
def HasPolarizationDifferential (S : Set W) : Prop :=
  Continuous (fun k => (γ.polarizationCharacter S k : ℂ)) ∧
  ∀ (c : ℝ → T) (H : (C).complexLie), R.IsPairTangent ((C).toMaximalCompact ∘ c) H.val →
    HasDerivAt (fun t => (γ.polarizationCharacter S (c t) : ℂ)) (γ.polarizationWeight S H) 0

def polarizationGroup (S : Set W) : Representation ℂ (T) (ULift.{w} ℂ) where
  toFun k := (γ.polarizationCharacter S k : ℂ) • 1
  map_one' := by rw [map_one,Units.val_one,one_smul]
  map_mul' k g := by rw [map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,mul_one,smul_smul]

def polarizationLie : (B).lie →ₗ⁅ℂ⁆ Module.End ℂ (ULift.{w} ℂ) where
  toFun x := γ.polarizationWeight S (γ.cartanPart h x) • 1
  map_add' x y := by rw [map_add,map_add,add_smul]
  map_smul' c x := by rw [map_smul,map_smul,RingHom.id_apply,smul_smul,smul_eq_mul]
  map_lie' {x y} := by
    rw [γ.cartanPart_bracket,map_zero,zero_smul,LieRing.of_associative_ring_bracket]
    simp only [mul_smul_comm,mul_one,smul_smul]
    rw [mul_comm,sub_self]

/-- The one-dimensional coefficient module of the polarization. -/
def polarizationLine (d : γ.HasPolarizationDifferential S) : ModuleRep.{v,u,w} (B).pair where
  Space := ULift.{w} ℂ
  groupAction := γ.polarizationGroup S
  lieAction := γ.polarizationLie h
  isGKModule := by
    refine ⟨fun _ => by unfold Langlands.FiniteVectors.IsFiniteVector; infer_instance,?_,?_,?_⟩
    · intro x l
      change Continuous (fun k => l ((γ.polarizationCharacter S k : ℂ) • x))
      simp only [map_smul,smul_eq_mul]
      exact d.1.mul continuous_const
    · intro c y hy x l
      let H : (C).complexLie := ⟨y.val,hy.1⟩
      have he : γ.cartanPart h y = H := γ.cartanPart_eq h y (by
        change y.val - y.val ∈ N; rw [sub_self]; exact Submodule.zero_mem _)
      change HasDerivAt (fun t => l ((γ.polarizationCharacter S (c t) : ℂ) • x))
        (l (γ.polarizationWeight S (γ.cartanPart h y) • x)) 0
      simp only [he,map_smul,smul_eq_mul]
      exact (d.2 c H hy.2).mul_const _
    · intro k y x
      change (γ.polarizationCharacter S k : ℂ) • γ.polarizationWeight S (γ.cartanPart h y) • x =
        γ.polarizationWeight S (γ.cartanPart h ((B).pair.ad k y)) • (γ.polarizationCharacter S k : ℂ) • x
      rw [γ.cartanPart_ad,smul_comm]

private theorem root_deriv {α : W} (ha : (C).IsRoot α) (c : ℝ → T) (H : (C).complexLie)
    (hc : R.IsPairTangent ((C).toMaximalCompact ∘ c) H.val) :
    HasDerivAt (fun t => ((C).compactRootCharacter α (c t) : ℂ)) (α H) 0 := by
  obtain ⟨Y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.2
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  have he (t : ℝ) : R.harishChandraPair.ad (((C).toMaximalCompact ∘ c) t) Y =
      ((C).compactRootCharacter α (c t) : ℂ) • Y := by
    rw [harishChandraPair_ad,pairAdjoint_eq_complexAdjoint]
    exact (C).adjoint_rootVector ha (c t) hy
  simpa only [he,hy H,map_smul,smul_eq_mul,hp,mul_one] using
    R.harishChandraPair_isCompatible.hasDerivAt_ad _ _ hc Y p

include h in
theorem differential_cross {α : W} (ha : α ∈ S) (ht : -(C).thetaWeight α ∈ S \ {α})
    (d : γ.HasPolarizationDifferential S) : γ.HasPolarizationDifferential (RootArrangement.cross S α) := by
  have hr : (C).IsRoot α := h.subset ha
  constructor
  · simp only [γ.polarizationCharacter_cross h ha ht]
    exact d.1.mul (Units.continuous_val.comp ((C).continuous_compactRootCharacter (-α)))
  intro c H hc
  have h0 : c 0 = 1 := (B).group_injective (hc.1.trans (map_one (B).ambient.groupHom).symm)
  have hd := (d.2 c H hc).mul (γ.root_deriv hr.neg c H hc)
  simp only [h0,map_one,Units.val_one,mul_one,one_mul,LinearMap.neg_apply] at hd
  simp only [γ.polarizationCharacter_cross h ha ht]
  rw [show γ.polarizationWeight (RootArrangement.cross S α) H = γ.polarizationWeight S H + -α H by
    simp only [polarizationWeight,γ.positiveRho_cross h ha,LinearMap.add_apply,LinearMap.sub_apply]
    abel]
  exact hd

end Langlands.RealReductive.VoganCharacterData
