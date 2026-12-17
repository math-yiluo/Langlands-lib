import Langlands.Global.HermitianSplitRoot
import Langlands.Global.HermitianSplitPatch

/-! # Transfer of congruence multipliers by a partial conjugacy -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module Set
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel
open RationalLattice AdelicGroupPoints

local notation "Af" => FiniteAdeles ℚ
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {σ τ τ' : AlgebraInvolution ℚ B} {Λ Γ Γ' : Subring B} {N : ℕ} {S : Finset (FinitePlace ℚ)}
local notation "Bf" => Af ⊗[ℚ] B
local notation "e" => framePlaceProjector S
local notation "T" => τ.baseChange Af
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

/-- The multipliers attained by the finite principal congruence subgroup. -/
def frameMultiplierLevel (τ : AlgebraInvolution ℚ B) (Γ : Subring B) (N : ℕ) : Set Afˣ :=
  (τ.baseChange Af).multiplier '' (τ.congruencePoints Γ N)

variable [Nontrivial B]

/-- The symmetric part of the order and the evenness of the level together
supply the factor two needed to take a square root at dyadic places. -/
theorem frameMultiplier_sub_one (hΛ : σ.IsStableOrder Λ) (hΓ : τ.IsStableOrder Γ)
    (hle : Γ ≤ Λ) (hs : ∀ z ∈ finiteAdelicOrder Γ, z + T z ∈ adelicFrameOrder Λ 2)
    (hd : 2 ∣ N) {x : Bfˣ} {r : Afˣ} (hx : (x,r) ∈ (T).similitudes)
    (hz : x.val - 1 ∈ adelicFrameOrder Γ N) : r.val - 1 ∈ frameScalarLevel (2*N) := by
  have hle' : finiteAdelicOrder Γ ≤ finiteAdelicOrder Λ := by
    apply Subring.topologicalClosure_mono
    exact Set.image_mono hle
  obtain ⟨z,hz,he⟩ := mem_frameScaledOrder.mp hz
  obtain ⟨t,ht,het⟩ := mem_frameScaledOrder.mp (hs z hz)
  have hzz := hle' ((finiteAdelicOrder Γ).mul_mem hz (involution_mem_frameOrder hΓ hz))
  have heq : x.val * T x.val = algebraMap Af Bf r.val := ((T).mem_similitudes_iff _).mp hx
  apply (scalar_mem_adelicFrameOrder_iff hΛ _ _).mp
  obtain ⟨k,hk⟩ := hd
  refine mem_frameScaledOrder.mpr ⟨t + k • (z * T z),
    (finiteAdelicOrder Λ).add_mem ht ((finiteAdelicOrder Λ).toAddSubgroup.nsmul_mem hzz k),?_⟩
  rw [map_sub,_root_.map_one,← heq,sub_eq_iff_eq_add.mp he.symm,(T).apply_add,
    (T).apply_one,map_nsmul (T).linear, Nat.mul_comm 2 N,mul_smul,smul_add,het,
    ← mul_smul,← hk,smul_add,smul_add,add_mul,mul_add,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm]
  abel

private theorem framePatch_congruent (hΓ' : τ'.IsStableOrder Γ') {c : Bf ≃ₐ[Af] Bf}
    (hc : ∀ z ∈ finiteAdelicOrder Γ, (1-e) • c z ∈ finiteAdelicOrder Γ')
    {u : Af} (hu : u - 1 ∈ frameScalarLevel N) {x : Bf} (hx : x - 1 ∈ adelicFrameOrder Γ N) :
    framePatch e (algebraMap Af Bf u) (c x) - 1 ∈ adelicFrameOrder Γ' N := by
  rw [framePatch_sub_one,← (algebraMap Af Bf).map_one,← map_sub]
  refine (adelicFrameOrder Γ' N).add_mem (smul_mem_frameScaledOrder
    ((scalar_mem_adelicFrameOrder_iff hΓ' _ _).mpr hu)
    (integral_smul_mem_frameOrder hΓ' (framePlaceProjector_integral S))) ?_
  obtain ⟨z,hz,he⟩ := mem_frameScaledOrder.mp hx
  refine mem_frameScaledOrder.mpr ⟨_,hc z hz,?_⟩
  rw [smul_comm,← map_nsmul,he,map_sub,_root_.map_one c, _root_.map_one]

/-- Transfer from a suborder with even symmetric parts to an order containing
its conjugate away from a finite set. -/
theorem frameMultiplierLevel_subset (hΛ : σ.IsStableOrder Λ) (hΓ : τ.IsStableOrder Γ)
    (hΓ' : τ'.IsStableOrder Γ') (hle : Γ ≤ Λ)
    (hs : ∀ z ∈ finiteAdelicOrder Γ, z + T z ∈ adelicFrameOrder Λ 2)
    {c : Bf ≃ₐ[Af] Bf} (hc : IsFrameConjugacyOn T (τ'.baseChange Af) (1-e) c)
    (hi : ∀ z ∈ finiteAdelicOrder Γ, (1-e) • c z ∈ finiteAdelicOrder Γ')
    (hn : N ≠ 0) (hd : 2 * framePlaceModulus S ∣ N) :
    frameMultiplierLevel τ Γ N ⊆ frameMultiplierLevel τ' Γ' N := by
  rintro _ ⟨⟨⟨x,r⟩,hx⟩,hg,rfl⟩
  change x.val - 1 ∈ finiteAdelicClosure (scaledLattice Γ N : Set B) ∧
    (↑x⁻¹ : Bf) - 1 ∈ finiteAdelicClosure (scaledLattice Γ N : Set B) at hg
  rw [← adelicFrameOrder_eq Γ hn] at hg
  have hr := frameMultiplier_sub_one hΛ hΓ hle hs ((dvd_mul_right _ _).trans hd) hx hg.1
  obtain ⟨u,hu,hui,huu⟩ := exists_frameScalarRoot hd hr
  refine ⟨⟨_,hc.patch_similitude (framePlaceProjector_idem S) huu hx⟩,?_,rfl⟩
  rw [congruencePoints,← adelicFrameOrder_eq Γ' hn]
  exact ⟨framePatch_congruent hΓ' hi hu hg.1,framePatch_congruent hΓ' hi hui hg.2⟩

end Langlands.Global.WeilSiegel
