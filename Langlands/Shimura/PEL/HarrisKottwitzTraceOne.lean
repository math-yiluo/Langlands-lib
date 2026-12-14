import Langlands.Shimura.PEL.HarrisKottwitzSymmetricOrder
import Mathlib.Tactic.NoncommRing

/-! # Integral correction by a central trace-one element -/

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An integral trace-one element with invertible difference from its conjugate. -/
structure CentralTraceOne (O : Subalgebra R A) (σ : AlgebraInvolution R A) where
  t : A
  mem : t ∈ O
  central (x : A) : Commute t x
  trace : t + σ t = 1
  diff : Aˣ
  diff_eq : (diff : A) = t - σ t
  inv_mem : (↑diff⁻¹ : A) ∈ O

namespace CentralTraceOne

variable {O : Subalgebra R A} {σ : AlgebraInvolution R A} (T : CentralTraceOne O σ)

theorem conjugate : σ T.t = 1 - T.t := eq_sub_of_add_eq' T.trace

theorem conjugate_mem : σ T.t ∈ O := by rw [T.conjugate]; exact O.sub_mem O.one_mem T.mem

theorem conjugate_central (x : A) : Commute (σ T.t) x := by
  rw [T.conjugate]
  exact (Commute.one_left _).sub_left (T.central x)

theorem discrim : (↑(-(T.diff ^ 2)) : A) = 4 * (T.t * σ T.t) - 1 := by
  rw [Units.val_neg, Units.val_pow_eq_pow_val, T.diff_eq, T.conjugate]
  noncomm_ring

theorem discrim_inv_mem : (↑(-(T.diff ^ 2))⁻¹ : A) ∈ O := by
  change -((↑(T.diff ^ 2)⁻¹ : A)) ∈ O
  rw [← inv_pow, Units.val_pow_eq_pow_val]
  exact O.neg_mem (O.pow_mem T.inv_mem _)

theorem norm_eq (x y : A) (hx : σ x = x) (hy : σ y = y) (hxy : Commute x y) :
    (x + T.t * y) * σ (x + T.t * y) =
      x ^ 2 + x * y + T.t * σ T.t * y ^ 2 := by
  have h₁ : x * (y * σ T.t) = σ T.t * (x * y) := by
    rw [← mul_assoc, (T.conjugate_central (x * y)).eq]
  have h₂ : T.t * y * x = T.t * (x * y) := by rw [mul_assoc, hxy.eq]
  have h₃ : T.t * y * (y * σ T.t) = T.t * σ T.t * y ^ 2 := by
    rw [mul_assoc T.t y, ← mul_assoc y, ← (T.conjugate_central (y * y)).eq,
      ← mul_assoc, sq]
  rw [σ.apply_add, σ.apply_mul, hx, hy, add_mul, mul_add, mul_add, h₁, h₂, h₃,
    ← add_assoc, add_assoc (x * x), ← add_mul, add_comm (σ T.t), T.trace, one_mul, sq x]

include T in
/-- Every self-adjoint integral unit admits an integral change of frame. -/
theorem normalize [IsNoetherianRing R] [IsLocalRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [T2Space R] [Module.Finite R O]
    (u : Aˣ) (hu : σ (u : A) = u) (ho : (u : A) ∈ O) (hoi : (↑u⁻¹ : A) ∈ O) :
    ∃ g : Aˣ, (g : A) ∈ O ∧ (↑g⁻¹ : A) ∈ O ∧ (g : A) * u * σ g = 1 := by
  obtain ⟨x,y,h⟩ := symmetricOrder_norm σ u hu ho hoi (T.t * σ T.t)
    (O.mul_mem T.mem T.conjugate_mem) (by rw [σ.apply_mul, σ.apply_apply])
    (fun z => (T.central z).mul_left (T.conjugate_central z)) _ T.discrim T.discrim_inv_mem
  let g := (x : A) + T.t * y
  have hg : g ∈ O := O.add_mem (symmetricOrder_mem x) (O.mul_mem T.mem (symmetricOrder_mem y))
  have hσ : σ g = (x : A) + (y : A) * σ T.t := by
    unfold g
    rw [σ.apply_add, σ.apply_mul, symmetricOrder_fixed, symmetricOrder_fixed]
  have hσo : σ g ∈ O := hσ.symm ▸ O.add_mem (symmetricOrder_mem x)
    (O.mul_mem (symmetricOrder_mem y) T.conjugate_mem)
  have hgu : Commute g (u : A) := (x.prop.2.2 _ (.refl _)).add_left
    ((T.central _).mul_left (y.prop.2.2 _ (.refl _)))
  have c := symmetricOrder_commute x y
  have hgg : Commute g (σ g) := by
    rw [hσ]
    exact ((Commute.refl _).add_left ((T.central _).mul_left c.symm)).add_right
      ((c.add_left ((T.central _).mul_left (.refl _))).mul_right (T.conjugate_central _).symm)
  have e : g * (↑u * σ g) = 1 := by
    rw [← mul_assoc, hgu.eq, mul_assoc, T.norm_eq x y (symmetricOrder_fixed x)
      (symmetricOrder_fixed y) c]
    exact h
  let G : Aˣ := ⟨g, ↑u * σ g, e, (hgu.mul_right hgg).eq.symm.trans e⟩
  exact ⟨G, hg, O.mul_mem ho hσo, (mul_assoc g _ _).trans e⟩

end CentralTraceOne
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
