import Langlands.Global.HermitianLineUnitary
import Langlands.Global.HermitianScaledOrder

/-! # Orders adapted to a weighted skew lattice -/
noncomputable section
set_option autoImplicit false
open Langlands.Shimura

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]

/-- Stability under the adjoint and the inclusion `W * W ⊆ 2 W`. -/
structure IsEvenFrameLattice (τ : AlgebraInvolution R D) (W : AddSubgroup D) : Prop where
  stable : ∀ {x}, x ∈ W → τ x ∈ W
  even : ∀ {x y}, x ∈ W → y ∈ W → ∃ z ∈ W, z + z = x * y

/-- The subgroup on which taking the skew part does not leave `W`. -/
def frameSplitLattice (τ : AlgebraInvolution R D) (W : AddSubgroup D) : AddSubgroup D :=
  W ⊓ (W.map (smulAddHom ℕ D 2)).comap (LinearMap.id - τ.linear).toAddMonoidHom

variable {τ : AlgebraInvolution R D} {W : AddSubgroup D}

theorem mem_frameSplitLattice {x : D} : x ∈ frameSplitLattice τ W ↔
    x ∈ W ∧ ∃ y ∈ W, y + y = x - τ x := by
  change (x ∈ W ∧ ∃ y ∈ W, (2 : ℕ) • y = x - τ x) ↔ _
  simp only [two_nsmul]

namespace IsEvenFrameLattice
variable (h : IsEvenFrameLattice τ W)
include h

theorem twice_mem {x : D} (hx : x ∈ W) : x + x ∈ frameSplitLattice τ W := by
  refine mem_frameSplitLattice.mpr ⟨W.add_mem hx hx, x - τ x, W.sub_mem hx (h.stable hx), ?_⟩
  rw [τ.apply_add]
  abel

theorem mul_mem {x y : D} (hx : x ∈ W) (hy : y ∈ W) : x*y ∈ frameSplitLattice τ W := by
  obtain ⟨z,hz,he⟩ := h.even hx hy
  rw [← he]
  exact h.twice_mem hz

omit h in
/-- Adjoin the integral scalars to the split lattice. -/
def order (h : IsEvenFrameLattice τ W) : Subring D where
  carrier := {x | ∃ n : ℤ, ∃ y ∈ frameSplitLattice τ W, (n : D) + y = x}
  zero_mem' := ⟨0,0,(frameSplitLattice τ W).zero_mem,by simp⟩
  one_mem' := ⟨1,0,(frameSplitLattice τ W).zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨n,x,hx,rfl⟩ ⟨m,y,hy,rfl⟩
    exact ⟨n+m,x+y,(frameSplitLattice τ W).add_mem hx hy,by rw [Int.cast_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨n,x,hx,rfl⟩
    exact ⟨-n,-x,(frameSplitLattice τ W).neg_mem hx,by rw [Int.cast_neg]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨n,x,hx,rfl⟩ ⟨m,y,hy,rfl⟩
    let H := frameSplitLattice τ W
    refine ⟨n*m, n • y + m • x + x*y, H.add_mem (H.add_mem (H.zsmul_mem hy n)
      (H.zsmul_mem hx m)) (h.mul_mem hx.1 hy.1), ?_⟩
    rw [Int.cast_mul, zsmul_eq_mul, zsmul_eq_mul, (Int.cast_commute m x).eq,
      add_mul, mul_add, mul_add]
    abel

theorem subset_order : frameSplitLattice τ W ≤ h.order.toAddSubgroup := by
  intro x hx
  exact ⟨0,x,hx,by simp⟩

theorem order_le {Λ : Subring D} (hW : W ≤ Λ.toAddSubgroup) : h.order ≤ Λ := by
  rintro _ ⟨n,y,hy,rfl⟩
  exact Λ.add_mem (intCast_mem Λ n) (hW hy.1)

omit h in
private theorem adjoint_int (τ : AlgebraInvolution R D) (n : ℤ) : τ (n : D) = (n : D) := by
  have he := map_zsmul τ.linear n (1 : D)
  simpa only [zsmul_eq_mul, mul_one, τ.apply_one] using he

theorem stable_order {x : D} (hx : x ∈ h.order) : τ x ∈ h.order := by
  obtain ⟨n,y,hy,rfl⟩ := hx
  obtain ⟨hw,z,hz,he⟩ := mem_frameSplitLattice.mp hy
  refine ⟨n,τ y,mem_frameSplitLattice.mpr ⟨h.stable hw,-z,W.neg_mem hz,?_⟩,?_⟩
  · rw [τ.apply_apply, ← neg_sub y, ← he]
    abel
  · rw [τ.apply_add, adjoint_int τ n]

theorem skew_part_mem {x : D} (hx : x ∈ h.order) : ∃ z ∈ W, z + z = x - τ x := by
  obtain ⟨n,y,hy,rfl⟩ := hx
  obtain ⟨_,z,hz,he⟩ := mem_frameSplitLattice.mp hy
  exact ⟨z,hz,by rw [he, τ.apply_add, adjoint_int τ n, add_sub_add_left_eq_sub]⟩

end IsEvenFrameLattice

/-- The displacement lattice with the line coefficient acting on the left. -/
def weightedFrameLattice (a : D) (Λ : Subring D) (M : ℕ) : AddSubgroup D :=
  (frameScaledOrder Λ M).comap (AddMonoidHom.mulLeft a)

variable {a : Dˣ} {Λ : Subring D} {d M : ℕ}

theorem mem_weightedFrameLattice {x : D} : x ∈ weightedFrameLattice a.val Λ M ↔
    ∃ y ∈ Λ, M • y = a.val * x := Iff.rfl

theorem weightedFrameLattice_le (hd : d • (↑a⁻¹ : D) ∈ Λ) (hm : d ∣ M) :
    weightedFrameLattice a.val Λ M ≤ Λ.toAddSubgroup := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_weightedFrameLattice.mp hx
  have hi : M • (↑a⁻¹ : D) ∈ Λ := by
    obtain ⟨k,rfl⟩ := hm
    rw [mul_comm,mul_smul]
    exact Λ.toAddSubgroup.nsmul_mem hd k
  have ht := Λ.mul_mem hi hy
  rw [smul_mul_assoc, ← mul_smul_comm, he, ← mul_assoc, a.inv_mul, one_mul] at ht
  exact ht

theorem even_weightedFrameLattice {σ : AlgebraInvolution R D} (h : IsFrameAdjoint σ a.val τ)
    (ha : σ a.val = a.val) (hs : ∀ {x}, x ∈ Λ → σ x ∈ Λ)
    (hd : d • (↑a⁻¹ : D) ∈ Λ) :
    IsEvenFrameLattice τ (weightedFrameLattice a.val Λ (2*d)) where
  stable {x} hx := by
    obtain ⟨y,hy,he⟩ := mem_weightedFrameLattice.mp hx
    refine mem_weightedFrameLattice.mpr ⟨σ y,hs hy,?_⟩
    rw [← map_nsmul σ.linear,he,σ.apply_mul,ha,h.adjoint]
  even {x y} hx hy := by
    obtain ⟨z,hz,he⟩ := mem_weightedFrameLattice.mp hx
    obtain ⟨w,hw,hf⟩ := mem_weightedFrameLattice.mp hy
    let u := (d • (↑a⁻¹ : D)) * w
    have hu : u ∈ Λ := Λ.mul_mem hd hw
    have he' : u + u = y := by
      unfold u
      rw [← two_nsmul, ← smul_mul_assoc, ← mul_smul, smul_mul_assoc, ← mul_smul_comm,
        hf, ← mul_assoc, a.inv_mul, one_mul]
    refine ⟨x*u,mem_weightedFrameLattice.mpr ⟨z*u,Λ.mul_mem hz hu,?_⟩,by rw [← mul_add,he']⟩
    rw [← smul_mul_assoc,he,mul_assoc]

theorem nsmul_mem_weightedFrameLattice (ha : d • a.val ∈ Λ) {x : D} (hx : x ∈ Λ) :
    (M*d) • x ∈ weightedFrameLattice a.val Λ M := by
  refine mem_weightedFrameLattice.mpr ⟨(d • a.val)*x,Λ.mul_mem ha hx,?_⟩
  rw [smul_mul_assoc, ← mul_smul, mul_smul_comm]

theorem nsmul_mem_frameSplitOrder (h : IsEvenFrameLattice τ (weightedFrameLattice a.val Λ M))
    (ha : d • a.val ∈ Λ) {x : D} (hx : x ∈ Λ) : (2*(M*d)) • x ∈ h.order := by
  rw [mul_smul, two_nsmul]
  exact h.subset_order (h.twice_mem (nsmul_mem_weightedFrameLattice ha hx))

section Rational
variable {B : Type} [Ring B] [Algebra ℚ B] {σ ρ : AlgebraInvolution ℚ B} {O : Subring B}

/-- The split order at a symmetric unit is full and stable under its adjoint. -/
theorem stable_frameSplitOrder (hO : σ.IsStableOrder O) (u : Bˣ)
    (h : IsEvenFrameLattice ρ (weightedFrameLattice u.val O M))
    (hm : 0 < M) (hi : M • (↑u⁻¹ : B) ∈ O) : ρ.IsStableOrder h.order where
  stable _ hx := h.stable_order hx
  fg := by
    let L := O.toAddSubgroup.toIntSubmodule
    have hf := (Submodule.fg_iff_addSubgroup_fg L).mpr hO.fg
    apply (Submodule.fg_iff_addSubgroup_fg h.order.toAddSubgroup.toIntSubmodule).mp
    exact hf.of_le (h.order_le (weightedFrameLattice_le hi (dvd_refl M)))
  span := by
    obtain ⟨n,hn,hn'⟩ := exists_nsmul_mem_order hO.span u.val
    let k := 2*(M*n)
    have hk : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold k; positivity)
    apply top_unique
    rw [← hO.span]
    refine Submodule.span_le.mpr fun x hx => ?_
    have hy : k • x ∈ h.order := nsmul_mem_frameSplitOrder h hn' hx
    have hz := Submodule.smul_mem (Submodule.span ℚ (h.order : Set B)) (k : ℚ)⁻¹
      (Submodule.subset_span hy)
    rwa [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hk] at hz

end Rational
end Langlands.Global.WeilSiegel
