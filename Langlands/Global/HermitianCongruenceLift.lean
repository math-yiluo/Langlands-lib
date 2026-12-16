import Langlands.Global.HermitianFrameCongruence

/-! # Lifting nearby vectors to weighted congruence isometries -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open Langlands.Shimura Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
    {σ : AlgebraInvolution R D} {a : D} {I : AddSubgroup D}
local notation "V" => (D × D × D)
local notation "e₁" => ((1,0,0) : V)
local notation "e₂" => ((0,1,0) : V)
local notation "e₃" => ((0,0,1) : V)

/-- The divisor for the reflection interchanging the first vector and `-v`. -/
def frameFirstLiftDivisor (σ : AlgebraInvolution R D) (a : D) (v : V) : D :=
  framePair σ a (e₁ + v) e₁

theorem frameFirstLiftDivisor_eq (v : V) :
    frameFirstLiftDivisor σ a v = a + a + σ (v.1 - 1) * a := by
  simp only [frameFirstLiftDivisor, framePair, Prod.fst_add, mul_zero, mul_one, add_zero,
    σ.apply_add, σ.apply_one, map_sub, add_mul, sub_mul, one_mul]
  abel

variable (h : IsFrameCongruenceLevel σ a I)

/-- The middle vector lifts by the hyperbolic pivot when the middle entry
and its inverse are congruent to one. -/
theorem lift_frameCongruence_middle (v : V) (hv : v - e₂ ∈ frameCongruenceLattice a I)
    (hn : framePair σ a v v = 0) (y : Dˣ) (hy : y.val = v.2.1)
    (hi : (↑y⁻¹ : D) - 1 ∈ I) :
    ∃ g ∈ frameCongruenceSubgroup h, g.val e₂ = v := by
  rcases v with ⟨x,b,z⟩
  change y.val = b at hy
  subst b
  have hv₀ := hv
  simp only [mem_frameCongruenceLattice, Prod.fst_sub, Prod.snd_sub, sub_zero] at hv
  have hn' : framePair σ a (x,y.val,z) (x,y.val,z) = 0 + σ 0 := by simpa using hn
  let g := frameChartIsometry σ a x y h.symm 0 z hn'
  have he : g.val e₂ = (x,y.val,z) := frameChartIsometry_apply σ a x y h.symm 0 z hn'
  have hm : (↑(σ.units y)⁻¹ : D) - 1 ∈ I := by
    simpa only [← σ.units_inv, σ.units_val, map_sub, σ.apply_one] using h.stable hi
  refine ⟨g, ?_, he⟩
  change IsFrameCongruent σ a I g
  refine ⟨?_, by rw [he]; exact hv₀, ?_⟩
  · have hx := h.adjoint_mem hv.1
    have hx' : (↑(σ.units y)⁻¹ : D) * (σ x * a) ∈ I := by
      simpa only [sub_mul, one_mul, sub_add_cancel] using I.add_mem (h.mul hm hx) hx
    simpa [g, frameChartIsometry, framePivot, mem_frameCongruenceLattice] using hx'
  · simpa [g, frameChartIsometry, framePivot, mem_frameCongruenceLattice] using hm

/-- A reflection in the sum followed on the input side by a sign on the line
lifts the first vector. Only products of two level entries separated by the
inverse divisor need to lie in the level. -/
theorem lift_frameCongruence_first (v : V) (hv : v - e₁ ∈ frameCongruenceLattice a I)
    (hn : framePair σ a v v = a) (d : Dˣ) (hd : d.val = frameFirstLiftDivisor σ a v)
    (hi : ∀ {i j : D}, i ∈ I → j ∈ I → i * (↑d⁻¹ : D) * j ∈ I) :
    ∃ g ∈ frameCongruenceSubgroup h, g.val e₁ = v := by
  let u := e₁ + v
  have he : d.val = framePair σ a u e₁ := hd
  have hu : d.val + σ d.val = framePair σ a u u := by
    rw [he, framePair_swap σ a h.symm, framePair_add_right σ a u e₁ v]
    unfold u
    rw [framePair_add_left σ a e₁ v v, framePair_add_right σ a e₁ e₁ v, hn]
    simp [framePair, add_comm]
  let f := frameReflectionUnitary σ a u d h.symm hu
  have hf : f.val e₁ = -v := by
    change e₁ - frameRight ((↑d⁻¹ : D) * framePair σ a u e₁) u = -v
    rw [← he, d.inv_mul, show frameRight 1 u = u by ext <;> simp [frameRight]]
    exact sub_add_eq_sub_sub _ _ _ |>.trans (by simp)
  let k := frameLineIsometry σ a (-1) (by simp)
  have hk : k.val e₁ = -e₁ := by
    change ((↑(-1 : Dˣ) : D) * 1, (0:D), (0:D)) = -e₁
    ext <;> simp
  have hg : (f*k).val e₁ = v := by
    change f.val (k.val e₁) = v
    rw [hk,map_neg,hf,neg_neg]
  have hv' := hv
  simp only [mem_frameCongruenceLattice, Prod.fst_sub, Prod.snd_sub, sub_zero] at hv'
  have hw : a * u.1 - d.val ∈ I := by
    rw [hd, frameFirstLiftDivisor_eq]
    have heq : a * u.1 - (a + a + σ (v.1 - 1) * a) =
        a * (v.1 - 1) - σ (v.1 - 1) * a := by
      simp only [u, Prod.fst_add, mul_add, mul_one, mul_sub]
      abel
    rw [heq]
    exact I.sub_mem hv'.1 (h.adjoint_mem hv'.1)
  have step (x : V) (hx : framePair σ a u x ∈ I) :
      f.val x - x ∈ frameCongruenceLattice a I := by
    change x - frameRight ((↑d⁻¹ : D) * framePair σ a u x) u - x ∈ frameCongruenceLattice a I
    rw [sub_right_comm, sub_self, zero_sub, AddSubgroup.neg_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · have ht := I.add_mem (hi hw hx) hx
      rw [sub_mul, d.mul_inv, sub_mul, one_mul, sub_add_cancel] at ht
      change a * (u.1 * ((↑d⁻¹ : D) * framePair σ a u x)) ∈ I
      rwa [← mul_assoc, ← mul_assoc]
    · simpa only [frameRight, u, Prod.snd_add, Prod.fst_add, zero_add, mul_assoc] using hi hv'.2.1 hx
    · simpa only [frameRight, u, Prod.snd_add, zero_add, mul_assoc] using hi hv'.2.2 hx
  refine ⟨f*k, ?_, hg⟩
  change IsFrameCongruent σ a I (f*k)
  have hk₂ : k.val e₂ = e₂ := Prod.ext (mul_zero _) rfl
  have hk₃ : k.val e₃ = e₃ := Prod.ext (mul_zero _) rfl
  refine ⟨by rw [hg]; exact hv, ?_, ?_⟩
  · change f.val (k.val e₂) - e₂ ∈ _
    rw [hk₂]
    apply step
    simpa [u,framePair] using h.stable hv'.2.2
  · change f.val (k.val e₃) - e₃ ∈ _
    rw [hk₃]
    apply step
    simpa [u,framePair] using h.stable hv'.2.1

end Langlands.Global.WeilSiegel
