import Langlands.Global.HermitianSplitCompletion
import Langlands.Global.HermitianOrderRatio

/-! # Unitary points of congruence levels for the split order -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Set
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

section Displacement
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] [Algebra ℚ D]
    {τ : AlgebraInvolution R D} {N : ℕ}

private theorem cancel_nat {x y : D} (hn : N ≠ 0) (he : N • x = N • y) : x = y := by
  simp only [← Nat.cast_smul_eq_nsmul ℚ] at he
  exact smul_right_injective (M := D) (Nat.cast_ne_zero.mpr hn : (N : ℚ) ≠ 0) he

private theorem unitary_displacement (g : τ.unitary) (hn : N ≠ 0)
    {z : D} (hz : N • z = g.val.val - 1) : z + τ z = -(N • (z * τ z)) := by
  have he := (τ.mem_unitary_iff g.val).mp g.property
  rw [sub_eq_iff_eq_add.mp hz.symm,τ.apply_add,τ.apply_one,map_nsmul τ.linear] at he
  apply cancel_nat hn
  rw [smul_add,smul_neg,← smul_mul_assoc,← mul_smul_comm]
  rw [add_mul,mul_add,mul_one,one_mul] at he
  apply eq_neg_of_add_eq_zero_left
  convert sub_eq_zero.mpr he using 1
  abel

omit [Algebra ℚ D] in
private theorem unitary_inverse (g : τ.unitary) : τ g.val.val = (↑g.val⁻¹ : D) := by
  apply g.val.isUnit.mul_left_cancel
  rw [(τ.mem_unitary_iff g.val).mp g.property,Units.mul_inv]

omit [Algebra ℚ D] in
private theorem scaled_weighted_iff {a : Dˣ} {Λ : Subring D} {M : ℕ} {x : D} :
    x ∈ weightedFrameLattice a.val Λ (N*M) ↔
      ∃ z ∈ weightedFrameLattice a.val Λ M, N • z = x := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_weightedFrameLattice.mp hx
    let z := (↑a⁻¹ : D) * (M • y)
    have hz : M • y = a.val * z := by unfold z; rw [← mul_assoc,a.mul_inv,one_mul]
    exact ⟨z,mem_weightedFrameLattice.mpr ⟨y,hy,hz⟩,a.isUnit.mul_left_cancel
      (by rw [mul_smul_comm,← hz,← mul_smul,he])⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy,he⟩ := mem_weightedFrameLattice.mp hz
    exact mem_weightedFrameLattice.mpr ⟨y,hy,by rw [mul_smul,he,mul_smul_comm]⟩

end Displacement

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {Λ : Subring B} {a : Bˣ} {M N d : ℕ}
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
local notation "u" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom j)) a
local notation "O" => finiteAdelicOrder Λ
local notation "V" => weightedFrameLattice (Units.val u) O
local notation "T" => τ.baseChange Af
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

private theorem unitary_mem_congruence_iff (hΛ : τ.IsStableOrder Λ) (hn : N ≠ 0)
    (g : (τ.baseChange Af).unitary) :
    (T).unitaryInclusion g ∈ τ.congruencePoints Λ N ↔ g.val.val - 1 ∈ adelicFrameOrder Λ N := by
  change (g.val.val - 1 ∈ finiteAdelicClosure (scaledLattice Λ N : Set B) ∧
    (↑g.val⁻¹ : Bf) - 1 ∈ finiteAdelicClosure (scaledLattice Λ N : Set B)) ↔ _
  rw [← adelicFrameOrder_eq Λ hn]
  refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
  obtain ⟨z,hz,he⟩ := mem_frameScaledOrder.mp hx
  refine mem_frameScaledOrder.mpr ⟨T z,involution_mem_frameOrder hΛ hz,?_⟩
  rw [← map_nsmul (T).linear,he,map_sub,(T).apply_one,unitary_inverse]

namespace IsEvenFrameLattice
variable (h : IsEvenFrameLattice τ (weightedFrameLattice a.val Λ M))
include h

private theorem unitary_weighted_iff (hΛ : σ.IsStableOrder Λ) (hm : 0 < M)
    (hi : M • (↑a⁻¹ : B) ∈ Λ) (ha : d • a.val ∈ Λ) (hn : N ≠ 0) (hd : (2*M)*d ∣ N)
    (hs : ∀ {x}, x ∈ V M → T x ∈ V M) (g : (τ.baseChange Af).unitary) :
    (T).unitaryInclusion g ∈ τ.congruencePoints h.order N ↔ g.val.val - 1 ∈ V (N*M) := by
  have hΓ := stable_frameSplitOrder hΛ a h hm hi
  have hle : finiteAdelicOrder h.order ≤ O := by
    apply Subring.topologicalClosure_mono
    exact Set.image_mono (h.order_le (weightedFrameLattice_le hi (dvd_refl M)))
  have hu : M • (↑(u)⁻¹ : Bf) ∈ O := by
    change M • j (↑a⁻¹ : B) ∈ O
    rw [← map_nsmul,diagonal_mem_frameOrder_iff hΛ]
    exact hi
  have hW : V M ≤ (O).toAddSubgroup := weightedFrameLattice_le (a := u) hu (dvd_refl M)
  have hprod {z : Bf} (hz : z ∈ O) (ht : T z ∈ O) (he : N • z = g.val.val - 1) :
      z + T z ∈ V (2*M) := by
    rw [unitary_displacement g hn he]
    apply AddSubgroup.neg_mem
    have ha' : d • (u).val ∈ O := by
      change d • j a.val ∈ O
      rw [← map_nsmul,diagonal_mem_frameOrder_iff hΛ]
      exact ha
    obtain ⟨k,hk⟩ := hd
    rw [hk,mul_smul]
    exact nsmul_mem_weightedFrameLattice (a := u) ha' ((O).toAddSubgroup.nsmul_mem ((O).mul_mem hz ht) k)
  rw [unitary_mem_congruence_iff hΓ hn g,scaled_weighted_iff (a := u)]
  constructor
  · intro hg
    obtain ⟨z,hz,he⟩ := mem_frameScaledOrder.mp hg
    have ht := hprod (hle hz) (hle (involution_mem_frameOrder hΓ hz)) he
    have hdif := h.completed_skew hΛ hm.ne' hz
    have htw : z + z ∈ V (2*M) := by
      have hw := (V (2*M)).add_mem hdif ht
      convert hw using 1
      abel
    obtain ⟨y,hy,hyz⟩ := (twice_weightedFrameLattice (a := u)).mp htw
    have heq : y = z := cancel_nat (N := 2) (by decide) (by simpa only [two_nsmul] using hyz)
    exact ⟨z,heq ▸ hy,he⟩
  · rintro ⟨z,hz,he⟩
    have ht := hprod (hW hz) (hW (hs hz)) he
    refine mem_frameScaledOrder.mpr ⟨z,h.mem_completed_of_split hΛ hm.ne' hz ?_,he⟩
    have htw : z + z ∈ V (2*M) := (twice_weightedFrameLattice (a := u)).mpr ⟨z,hz,rfl⟩
    rw [show z - T z = z + z - (z + T z) by abel]
    exact (V (2*M)).sub_mem htw ht

/-- At divisible levels the unitary part of the split order congruence is
precisely the weighted line displacement condition. -/
theorem unitary_level_iff (hΛ : σ.IsStableOrder Λ) (hm : 0 < M)
    (hi : M • (↑a⁻¹ : B) ∈ Λ) (ha : d • a.val ∈ Λ) (hn : N ≠ 0) (hd : (2*M)*d ∣ N)
    (ht : IsFrameAdjoint σ a.val τ) (hs : σ a.val = a.val)
    (g : (τ.baseChange Af).unitary) :
    (T).unitaryInclusion g ∈ τ.congruencePoints h.order N ↔
      j a.val * (g.val.val - 1) ∈ adelicFrameOrder Λ (N*M) := by
  refine h.unitary_weighted_iff hΛ hm hi ha hn hd ?_ g
  intro x hx
  obtain ⟨y,hy,he⟩ := (mem_weightedFrameLattice (a := u)).mp hx
  let S := σ.baseChange Af
  have hu : S (u).val = (u).val := by
    change j (σ a.val) = j a.val
    rw [hs]
  have he' : S x * (u).val = (u).val * T x := (ht.baseChange Af).adjoint x
  refine (mem_weightedFrameLattice (a := u)).mpr ⟨S y,involution_mem_frameOrder hΛ hy,?_⟩
  rw [← map_nsmul S.linear, he,S.apply_mul,hu,he']

end IsEvenFrameLattice

/-- A finite adelic line isometry viewed as a similitude with multiplier one. -/
def IsFrameAdjoint.finiteInclusion {b : B} (ht : IsFrameAdjoint σ b τ) :
    frameLineGroup (σ.baseChange Af) (j b) →* (T).similitudes :=
  (T).unitaryInclusion.comp (ht.baseChange Af).equiv.toMonoidHom

theorem IsEvenFrameLattice.preimage_congruencePoints {b : rationalLevels σ}
    (hb : IsUnit (b : B)) (h : IsEvenFrameLattice τ (weightedFrameLattice (b : B) Λ M))
    (hΛ : σ.IsStableOrder Λ) (hm : 0 < M)
    (hi : M • (↑hb.unit⁻¹ : B) ∈ Λ) (ha : d • (b : B) ∈ Λ)
    (hn : N ≠ 0) (hd : (2*M)*d ∣ N) (ht : IsFrameAdjoint σ (b : B) τ) :
    ht.finiteInclusion ⁻¹' (τ.congruencePoints h.order N : Set (T).similitudes) =
      frameLineLevel σ b Λ (N*M) := by
  ext g
  exact IsEvenFrameLattice.unitary_level_iff (a := hb.unit) h hΛ hm hi ha hn hd ht
    (sub_eq_zero.mp b.property) ((ht.baseChange Af).equiv g)

end Langlands.Global.WeilSiegel
