import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # Interpolating points of smooth affine schemes through a nilpotent thickening -/

noncomputable section
universe u v

open Polynomial

namespace Langlands.Ngo.Hitchin.FrameWeil

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]

private def intervalIdeal (A : Type u) [CommRing A] : Ideal A[X] :=
  nilradical A[X] ⊓ (RingHom.ker (aeval (0 : A)) ⊓ RingHom.ker (aeval (1 : A)))

private theorem interval_eq (p q : A[X])
    (hn : p - q ∈ nilradical A[X])
    (h₀ : aeval (0 : A) p = aeval (0 : A) q)
    (h₁ : aeval (1 : A) p = aeval (1 : A) q) :
    Ideal.Quotient.mk (intervalIdeal A) p = Ideal.Quotient.mk (intervalIdeal A) q := by
  exact Ideal.Quotient.eq.mpr ⟨hn, RingHom.mem_ker.mpr (by rw [map_sub, h₀, sub_self]),
    RingHom.mem_ker.mpr (by rw [map_sub, h₁, sub_self])⟩

/-- Two sections agreeing over the reduction of a Noetherian ring are
joined by a polynomial family constant on that reduction. -/
theorem interpolate [IsNoetherianRing A] [Algebra.FormallySmooth A B]
    (f g : B →ₐ[A] A) (h : ∀ x, IsNilpotent (g x - f x)) :
    ∃ p : B →ₐ[A] A[X], (aeval (0 : A)).comp p = f ∧ (aeval (1 : A)).comp p = g ∧
      ∀ x, IsNilpotent (p x - C (f x)) := by
  let I := intervalIdeal A
  have hI : IsNilpotent I := (Ideal.FG.isNilpotent_iff_le_nilradical
    (IsNoetherian.noetherian I)).mpr inf_le_left
  let d (x : B) := C (f x) + X * C (g x - f x)
  have h₀ (x : B) : aeval (0 : A) (d x) = f x := by simp [d]
  have h₁ (x : B) : aeval (1 : A) (d x) = g x := by simp [d]
  have hn (x : B) : d x - C (f x) ∈ nilradical A[X] := by
    unfold d
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ X (mem_nilradical.mpr ((h x).map C))
  let r : B →ₐ[A] A[X] ⧸ I :=
    { toFun := fun x => Ideal.Quotient.mk I (d x)
      map_zero' := by simp [d]
      map_one' := by simp [d]
      map_add' := by
        intro x y
        rw [← map_add]
        apply congrArg (Ideal.Quotient.mk I)
        simp only [d, map_add, map_sub]
        ring
      map_mul' := by
        intro x y
        rw [← map_mul]
        apply interval_eq
        · apply Ideal.Quotient.eq.mp
          have he (z : B) := Ideal.Quotient.eq.mpr (hn z)
          simp only [he, map_mul]
        · rw [map_mul, h₀, h₀, h₀, map_mul]
        · rw [map_mul, h₁, h₁, h₁, map_mul]
      commutes' := by
        intro a
        simp only [d, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
          map_zero, mul_zero, add_zero]
        rfl }
  let p := Algebra.FormallySmooth.lift I hI r
  have hp (x : B) : p x - d x ∈ I :=
    Ideal.Quotient.eq.mp (Algebra.FormallySmooth.mk_lift I hI r x)
  refine ⟨p, ?_, ?_, ?_⟩
  · ext x
    exact (sub_eq_zero.mp ((map_sub (aeval (0 : A)) (p x) (d x)).symm.trans
      (RingHom.mem_ker.mp (hp x).2.1))).trans (h₀ x)
  · ext x
    exact (sub_eq_zero.mp ((map_sub (aeval (1 : A)) (p x) (d x)).symm.trans
      (RingHom.mem_ker.mp (hp x).2.2))).trans (h₁ x)
  · intro x
    apply mem_nilradical.mp
    rw [← sub_add_sub_cancel (p x) (d x) (C (f x))]
    exact Ideal.add_mem _ (hp x).1 (hn x)

end Langlands.Ngo.Hitchin.FrameWeil
