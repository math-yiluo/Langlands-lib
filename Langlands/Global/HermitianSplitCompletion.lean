import Langlands.Global.HermitianSplitOrder
import Langlands.Global.HermitianAdelicOrder

/-! # The split order after finite adelic completion -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module Set
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel
open RationalLattice AdelicGroupPoints

section Weighted
variable {D : Type} [Ring D] {Λ : Subring D} {a : Dˣ} {M : ℕ} {x : D}

theorem twice_weightedFrameLattice : x ∈ weightedFrameLattice a.val Λ (2*M) ↔
    ∃ z ∈ weightedFrameLattice a.val Λ M, z + z = x := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_weightedFrameLattice.mp hx
    let z := (↑a⁻¹ : D) * (M • y)
    have hz : M • y = a.val * z := by unfold z; rw [← mul_assoc,a.mul_inv,one_mul]
    refine ⟨z,mem_weightedFrameLattice.mpr ⟨y,hy,hz⟩,a.isUnit.mul_left_cancel ?_⟩
    rw [mul_add,← hz,← two_nsmul,← mul_smul,he]
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy,he⟩ := mem_weightedFrameLattice.mp hz
    exact mem_weightedFrameLattice.mpr ⟨y,hy,by rw [mul_smul,two_nsmul,he,mul_add]⟩

end Weighted

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : T2Space Bf :=
  (coordinateEquiv Af (Module.finBasis ℚ B)).toHomeomorph.isEmbedding.t2Space

private theorem dense_diagonal : DenseRange (j : B → Bf) := by
  let b := finBasis ℚ B
  let e := coordinateEquiv Af b
  have hd : DenseRange (fun z : Fin (finrank ℚ B) → ℚ => fun i => algebraMap ℚ Af (z i)) :=
    DenseRange.piMap fun _ => denseRange_finiteAdeles_algebraMap ℚ
  refine (e.symm.surjective.denseRange.comp hd e.symm.continuous).mono ?_
  rintro _ ⟨z,rfl⟩
  refine ⟨b.equivFun.symm z,e.injective ?_⟩
  rw [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  change e ((1 : Af) ⊗ₜ[ℚ] b.equivFun.symm z) i = _
  simp [e,coordinateEquiv,Algebra.TensorProduct.equivPiOfFiniteBasis_apply,
    Finsupp.single_apply,Algebra.algebraMap_eq_smul_one]

/-- The left preimage of the scaled finite adelic order under the rational weight. -/
def completedWeightedFrameLattice (a : B) (Λ : Subring B) (M : ℕ) : AddSubgroup Bf :=
  weightedFrameLattice (j a) (finiteAdelicOrder Λ) M

variable {σ τ : AlgebraInvolution ℚ B} {Λ : Subring B} {a : Bˣ} {M : ℕ}
local notation "O" => finiteAdelicOrder Λ
local notation "W" => weightedFrameLattice a.val Λ
local notation "V" => completedWeightedFrameLattice a.val Λ
local notation "T" => τ.baseChange Af

theorem diagonal_mem_frameOrder_iff (hΛ : σ.IsStableOrder Λ) (x : B) : j x ∈ O ↔ x ∈ Λ := by
  obtain ⟨b,hb⟩ := exists_order_basis_span Λ hΛ.fg hΛ.span
  change (1 : Af) ⊗ₜ[ℚ] x ∈ finiteAdelicClosure (Λ : Set B) ↔ x ∈ Λ
  rw [← show (Λ.toAddSubgroup.toIntSubmodule : Set B) = (Λ : Set B) from rfl, ← hb,
    finiteAdelicClosure, closure_intSpan_diagonal, diagonal_mem_adelicIntegralSpan_iff, hb]
  rfl

theorem diagonal_mem_weightedFrameLattice_iff (hΛ : σ.IsStableOrder Λ) (hm : M ≠ 0) (x : B) :
    j x ∈ V M ↔ x ∈ W M := by
  change j a.val * j x ∈ frameScaledOrder O M ↔ a.val * x ∈ frameScaledOrder Λ M
  rw [← _root_.map_mul]
  have hn : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [mem_frameScaledOrder,mem_frameScaledOrder]
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨(M : ℚ)⁻¹ • (a.val*x), (diagonal_mem_frameOrder_iff hΛ _).mp ?_, ?_⟩
    · rw [_root_.map_smul,← he,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn]
      exact hy
    · rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ hn]
  · rintro ⟨y,hy,he⟩
    exact ⟨j y,(diagonal_mem_frameOrder_iff hΛ _).mpr hy,by rw [← map_nsmul,he]⟩

private theorem weighted_clopen (hΛ : σ.IsStableOrder Λ) (hm : M ≠ 0) :
    IsClopen (V M : Set Bf) := by
  have h := adelicFrameOrder_compact_open hΛ hm
  have hc : Continuous (fun x : Bf => j a.val * x) := continuous_const.mul continuous_id
  exact ⟨h.1.isClosed.preimage hc,h.2.preimage hc⟩

namespace IsEvenFrameLattice
variable (h : IsEvenFrameLattice τ (weightedFrameLattice a.val Λ M))
include h

/-- The skew difference of any element of the completed order lies in twice
its completed weighted lattice. -/
theorem completed_skew (hΛ : σ.IsStableOrder Λ) (hm : M ≠ 0) {x : Bf}
    (hx : x ∈ finiteAdelicOrder h.order) : x - T x ∈ V (2*M) := by
  have hT : Continuous T := IsModuleTopology.continuous_of_linearMap (T).linear
  have hn := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hm
  have hc := (weighted_clopen (a := a) hΛ hn).isClosed.preimage (continuous_id.sub hT)
  change x ∈ closure (j '' (h.order : Set B)) at hx
  refine closure_minimal ?_ hc hx
  rintro _ ⟨y,hy,rfl⟩
  change j y - j (τ y) ∈ V (2*M)
  rw [← _root_.map_sub,diagonal_mem_weightedFrameLattice_iff hΛ hn]
  exact twice_weightedFrameLattice.mpr (h.skew_part_mem hy)

/-- The weighted part of the completed order is cut out by the same two
lattice tests as over the rationals. -/
theorem mem_completed_of_split (hΛ : σ.IsStableOrder Λ) (hm : M ≠ 0) {x : Bf}
    (hx : x ∈ V M) (hs : x - T x ∈ V (2*M)) : x ∈ finiteAdelicOrder h.order := by
  have hT : Continuous T := IsModuleTopology.continuous_of_linearMap (T).linear
  have hn := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hm
  have ho := (weighted_clopen (a := a) hΛ hn).isOpen.preimage (continuous_id.sub hT)
  change x ∈ closure (j '' (h.order : Set B))
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨_,⟨hu,hw,ht⟩,y,rfl⟩ := mem_closure_iff.mp (dense_diagonal x)
    _ (hU.inter ((weighted_clopen (a := a) hΛ hm).isOpen.inter ho)) ⟨hxU,hx,hs⟩
  change j y - j (τ y) ∈ V (2*M) at ht
  rw [← _root_.map_sub,diagonal_mem_weightedFrameLattice_iff hΛ hn] at ht
  exact ⟨j y,hu,y,h.subset_order (mem_frameSplitLattice.mpr
    ⟨(diagonal_mem_weightedFrameLattice_iff hΛ hm y).mp hw,twice_weightedFrameLattice.mp ht⟩),rfl⟩

end IsEvenFrameLattice
end Langlands.Global.WeilSiegel
