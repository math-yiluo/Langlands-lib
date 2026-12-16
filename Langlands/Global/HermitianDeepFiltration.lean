import Langlands.Global.CompactFiltrationContraction
import Langlands.Global.HermitianCongruenceLift

/-! # Deep congruence filtrations for the two distinguished frame vectors -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

open Langlands.Shimura Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] [TopologicalSpace D]

/-- Half products with and without the inverse line coefficient improve precision. -/
structure IsDeepFrameFiltration (σ : AlgebraInvolution R D) (a : Dˣ) (c : R)
    (J : ℕ → AddSubgroup D) : Prop extends IsSeparatedCompactFiltration J where
  symm : σ a.val = a.val
  half : c + c = 1
  stable : ∀ {n x}, x ∈ J n → σ x ∈ J n
  prod : ∀ {n m x y}, x ∈ J n → y ∈ J m → c • (x * y) ∈ J (n+m+1)
  weighted : ∀ {n m x y}, x ∈ J n → y ∈ J m → c • (x * (↑a⁻¹ : D) * y) ∈ J (n+m+1)

namespace IsDeepFrameFiltration
variable {σ : AlgebraInvolution R D} {a : Dˣ} {c : R} {J : ℕ → AddSubgroup D}
    (h : IsDeepFrameFiltration σ a c J)
include h

theorem mul {n m : ℕ} {x y : D} (hx : x ∈ J n) (hy : y ∈ J m) : x*y ∈ J (n+m+1) := by
  have ht := h.prod hx hy
  simpa only [← add_smul,h.half,one_smul] using (J _).add_mem ht ht

/-- The first term determines the weighted column condition. -/
theorem level : IsFrameCongruenceLevel σ a.val (J 0) where
  symm := h.symm
  stable := h.stable
  mul hx hy := h.step 0 (h.mul hx hy)
  weighted {x y} hx hy := by
    have ht := h.weighted hx hy
    rw [mul_assoc x, ← mul_assoc (↑a⁻¹ : D), a.inv_mul, one_mul] at ht
    apply h.step 0
    simpa only [← add_smul,h.half,one_smul] using (J _).add_mem ht ht

variable [T2Space D] [IsTopologicalRing D]
local notation "V" => (D × D × D)
local notation "e₁" => ((1,0,0) : V)
local notation "e₂" => ((0,1,0) : V)

/-- On the null fiber the middle coordinate is an invertible pivot. -/
theorem lift_middle (v : V) (hv : v - e₂ ∈ frameCongruenceLattice a.val (J 0))
    (hn : framePair σ a.val v v = 0) :
    ∃ g ∈ frameCongruenceSubgroup h.level, g.val e₂ = v := by
  have hw : v.2.1 - 1 ∈ J 0 := hv.2.1
  obtain ⟨y,z,hy,hz,hi⟩ := h.toIsSeparatedCompactFiltration.exists_inv_correction 1 _ hw
    (fun n x hx => by simpa using h.mul hw hx)
    (fun n x hx => by simpa using h.mul hx hw)
  apply lift_frameCongruence_middle h.level v hv hn y
  · simpa [add_comm] using hy
  · simpa [hi] using hz

/-- On the coefficient fiber the reflection divisor is invertible with the
required bound on both sides of its inverse. -/
theorem lift_first (v : V) (hv : v - e₁ ∈ frameCongruenceLattice a.val (J 0))
    (hn : framePair σ a.val v v = a.val) :
    ∃ g ∈ frameCongruenceSubgroup h.level, g.val e₁ = v := by
  let b := c • (↑a⁻¹ : D)
  let u : Dˣ := ⟨a.val + a.val, b, by
    unfold b
    rw [add_mul, mul_smul_comm,a.mul_inv, ← add_smul,h.half,one_smul], by
    unfold b
    rw [mul_add,smul_mul_assoc,a.inv_mul,← add_smul,h.half,one_smul]⟩
  have hw : σ (v.1 - 1) * a.val ∈ J 0 := h.level.adjoint_mem hv.1
  have hb {n m : ℕ} {x y : D} (hx : x ∈ J n) (hy : y ∈ J m) :
      x * (↑u⁻¹ : D) * y ∈ J (n+m+1) := by
    change x * (c • (↑a⁻¹ : D)) * y ∈ _
    rw [mul_smul_comm,smul_mul_assoc]
    exact h.weighted hx hy
  obtain ⟨d,z,hd,hz,hi⟩ := h.toIsSeparatedCompactFiltration.exists_inv_correction u _ hw
    (fun n x hx => by simpa only [Nat.zero_add] using hb hw hx)
    (fun n x hx => hb hx hw)
  apply lift_frameCongruence_first h.level v hv hn d
  · rw [frameFirstLiftDivisor_eq]; exact hd
  · intro i j hi' hj
    rw [hi,mul_add,add_mul,← mul_assoc i,← mul_assoc i]
    exact (J 0).add_mem (h.step 0 (hb hi' hj)) (h.step 0 (hb (h.step 0 (hb hi' hz)) hj))

end IsDeepFrameFiltration
end Langlands.Global.WeilSiegel
