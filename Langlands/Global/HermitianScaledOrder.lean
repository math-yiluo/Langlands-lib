import Langlands.Global.HermitianOrderFiltration
import Langlands.Global.HermitianComplementTwist

/-! # Weighted frame levels from integer multiples of orders -/
noncomputable section
set_option autoImplicit false
open Langlands.Shimura

namespace Langlands.Global.WeilSiegel

/-- Clearing a denominator against an arbitrary full rational order. -/
theorem exists_nsmul_mem_order {B : Type} [Ring B] [Algebra ℚ B] {Λ : Subring B}
    (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) (x : B) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ Λ := by
  have hx : x ∈ Submodule.span ℚ (Λ : Set B) := hspan.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨1,one_pos,by rwa [one_smul]⟩
  | zero => exact ⟨1,one_pos,by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨n,hn,hx⟩ := ihx
    obtain ⟨m,hm,hy⟩ := ihy
    refine ⟨m*n,mul_pos hm hn,?_⟩
    rw [smul_add,mul_smul, mul_smul, smul_comm m n y]
    exact Λ.add_mem (Λ.toAddSubgroup.nsmul_mem hx m) (Λ.toAddSubgroup.nsmul_mem hy n)
  | smul q x _ ih =>
    obtain ⟨n,hn,hx⟩ := ih
    refine ⟨q.den*n,mul_pos q.den_pos hn,?_⟩
    rw [mul_smul, smul_comm n q, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact Λ.toAddSubgroup.zsmul_mem hx q.num

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]

/-- The additive level of a frame in an order, before weighting a column. -/
def frameScaledOrder (O : Subring D) (M : ℕ) : AddSubgroup D :=
  O.toAddSubgroup.map (smulAddHom ℕ D M)

variable {O : Subring D} {M N d : ℕ} {σ : AlgebraInvolution R D} {c e : R} {a b u : Dˣ}

theorem mem_frameScaledOrder {x : D} : x ∈ frameScaledOrder O M ↔ ∃ y ∈ O, M • y = x := Iff.rfl

theorem smul_mem_frameScaledOrder {x : D} (hx : x ∈ frameScaledOrder O M)
    (he : ∀ {y}, y ∈ O → e • y ∈ O) : e • x ∈ frameScaledOrder O M := by
  obtain ⟨y,hy,rfl⟩ := mem_frameScaledOrder.mp hx
  exact mem_frameScaledOrder.mpr ⟨e • y,he hy,smul_comm _ _ _⟩

theorem mul_mem_frameScaledOrder {x y : D} (hx : x ∈ frameScaledOrder O M) (hy : y ∈ O) :
    x*y ∈ frameScaledOrder O M := by
  obtain ⟨z,hz,rfl⟩ := mem_frameScaledOrder.mp hx
  exact mem_frameScaledOrder.mpr ⟨z*y,O.mul_mem hz hy,(smul_mul_assoc _ _ _).symm⟩

/-- A unit of the order preserves all the scaled lattices on the right. -/
theorem complementFrameTwist_scaledOrder (he : e*e = e)
    (hp : ∀ {x}, x ∈ O → e • x ∈ O) (hb : b.val ∈ O) (hi : (↑b⁻¹ : D) ∈ O)
    (ht : (1-e) • (σ b.val * u.val * b.val) = (1-e) • a.val) :
    IsComplementFrameTwist σ a u b e (frameScaledOrder O M) where
  idem := he
  twist := ht
  project {x} hx := by
    rw [sub_smul,one_smul]
    exact (frameScaledOrder O M).sub_mem hx (smul_mem_frameScaledOrder hx hp)
  right hx := mul_mem_frameScaledOrder hx hb
  rightInv hx := mul_mem_frameScaledOrder hx hi

private theorem half_product_scaledOrder (hc : c+c = 1) (hm : 2*N*d ∣ M)
    {t x y : D} (ht : d • t ∈ O) (hx : x ∈ frameScaledOrder O M) (hy : y ∈ frameScaledOrder O M) :
    ∃ z ∈ frameScaledOrder O M, (N : R) • z = c • (x*t*y) := by
  obtain ⟨u,hu,rfl⟩ := mem_frameScaledOrder.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_frameScaledOrder.mp hy
  obtain ⟨k,hk⟩ := hm
  have htk : (d*k) • t ∈ O := by
    rw [mul_comm,mul_smul]
    exact O.toAddSubgroup.nsmul_mem ht k
  refine ⟨M • (u * ((d*k) • t) * v),mem_frameScaledOrder.mpr
    ⟨_,O.mul_mem (O.mul_mem hu htk) hv,rfl⟩,?_⟩
  simp only [← Nat.cast_smul_eq_nsmul R,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  have hc' : c * 2 = 1 := by rw [mul_two,hc]
  have hM : (M : R) = 2 * (N : R) * d * k := by rw [hk]; norm_cast
  rw [Nat.cast_mul,hM]
  linear_combination -(2 * (N : R)^2 * d^2 * k^2) * hc'

/-- A multiple of twice the modulus times a denominator for the inverse
coefficient realizes both half product inclusions. -/
theorem frameOrderLevel_of_dvd (ha : σ a.val = a.val) (hc : c+c = 1)
    (hs : ∀ {x}, x ∈ O → σ x ∈ O) (hd : d • (↑a⁻¹ : D) ∈ O) (hm : 2*N*d ∣ M) :
    IsFrameOrderLevel σ a c (N : R) (frameScaledOrder O M) where
  symm := ha
  half := hc
  stable {x} hx := by
    obtain ⟨y,hy,rfl⟩ := mem_frameScaledOrder.mp hx
    exact mem_frameScaledOrder.mpr ⟨σ y,hs hy,(map_nsmul σ.linear M y).symm⟩
  scale hx := by
    rw [Nat.cast_smul_eq_nsmul]
    exact (frameScaledOrder O M).nsmul_mem hx N
  prod hx hy := by
    have ht : d • (1 : D) ∈ O := O.toAddSubgroup.nsmul_mem O.one_mem d
    simpa only [mul_one] using half_product_scaledOrder hc hm ht hx hy
  weighted hx hy := half_product_scaledOrder hc hm hd hx hy

end Langlands.Global.WeilSiegel
