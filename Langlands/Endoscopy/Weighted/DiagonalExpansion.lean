import Langlands.Endoscopy.Weighted.DiagonalGalois
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Ring.GeomSum

/-! # Formal expansion at the marked fibre of a diagonal chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalChart
open PowerSeries

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {K ι : Type*} [Field K] {n : ℕ}

private theorem lift_root (hn : (n : K) ≠ 0) (a : K) (ha : a ≠ 0)
    (b : PowerSeries K) (hb : constantCoeff b = a ^ n) :
    ∃ y : PowerSeries K, y ^ n = b ∧ constantCoeff y = a := by
  let I : Ideal (PowerSeries K) := Ideal.span {X}
  let f : Polynomial (PowerSeries K) := Polynomial.X ^ n - Polynomial.C b
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ (by intro h; simp [h] at hn)
  have h₁ : f.eval (C a) ∈ I := by
    rw [show I = Ideal.span {X} from rfl, Ideal.mem_span_singleton, X_dvd_iff]
    simp [f, hb]
  have h₂ : IsUnit (f.derivative.eval (C a)) := by
    rw [isUnit_iff_constantCoeff]
    simp [f, Polynomial.derivative_X_pow, hn, ha]
  obtain ⟨y, hy, hm⟩ := HenselianRing.is_henselian (I := I) f hf (C a) h₁
    (h₂.map (Ideal.Quotient.mk I))
  refine ⟨y, ?_, ?_⟩
  · simpa [f, Polynomial.IsRoot, sub_eq_zero] using hy
  · simpa [I, Ideal.mem_span_singleton, X_dvd_iff, sub_eq_zero] using hm

variable (D : DiagonalChart K ι) [NeZero n]

private theorem point_pow (o : D.Coord n →ₐ[K] K) (ht : o (D.t n) = 0) (i : ι) :
    o (D.z n i) ^ n = D.a i := by
  rw [← map_pow, z_pow]
  simp [rhs, ht, zero_pow (NeZero.ne n)]

private theorem exists_expansion (hn : (n : K) ≠ 0)
    (o : D.Coord n →ₐ[K] K) (ht : o (D.t n) = 0) :
    ∃ f : D.Coord n →ₐ[K] PowerSeries K, f (D.t n) = X ∧ ∀ x, constantCoeff (f x) = o x := by
  have hr (i : ι) : ∃ y : PowerSeries K, y ^ n = D.rhs n X i ∧ constantCoeff y = o (D.z n i) := by
    apply lift_root hn
    · intro h
      apply D.ne i
      rw [← D.point_pow o ht i, h, zero_pow (NeZero.ne n)]
    · rw [D.point_pow o ht]
      simp [rhs, zero_pow (NeZero.ne n)]
  choose y hy hc using hr
  let f := D.lift n X y hy
  refine ⟨f, D.lift_t _ _ _ _, ?_⟩
  have he : constantCoeff.comp f.toRingHom = o.toRingHom := by
    apply D.ringHom_ext n
    · intro a; simp
    · simp [f, ht]
    · intro i; simp [f, hc]
  exact DFunLike.congr_fun he

/-- Expansion with the parameter sent to `X` and the given constant point. -/
def expansion (hn : (n : K) ≠ 0) (o : D.Coord n →ₐ[K] K) (ht : o (D.t n) = 0) :
    D.Coord n →ₐ[K] PowerSeries K := (D.exists_expansion hn o ht).choose

@[simp] theorem expansion_t (hn : (n : K) ≠ 0) (o : D.Coord n →ₐ[K] K) (ht : o (D.t n) = 0) :
    D.expansion hn o ht (D.t n) = X := (D.exists_expansion hn o ht).choose_spec.1

@[simp] theorem constantCoeff_expansion (hn : (n : K) ≠ 0) (o : D.Coord n →ₐ[K] K)
    (ht : o (D.t n) = 0) (x : D.Coord n) :
    constantCoeff (D.expansion hn o ht x) = o x := (D.exists_expansion hn o ht).choose_spec.2 x

/-- Uniqueness also applies to expansions semilinear in the coefficient field. -/
theorem expansion_ext (hn : (n : K) ≠ 0) {f g : D.Coord n →+* PowerSeries K}
    (ha : ∀ a, f (algebraMap K _ a) = g (algebraMap K _ a)) (ht : f (D.t n) = g (D.t n))
    (h₀ : constantCoeff (f (D.t n)) = 0)
    (hc : ∀ x, constantCoeff (f x) = constantCoeff (g x)) : f = g := by
  apply D.ringHom_ext n ha ht
  intro i
  have hp : f (D.z n i) ^ n = g (D.z n i) ^ n := by
    rw [← map_pow, ← map_pow, z_pow]
    simp only [rhs, map_add, map_mul, map_pow, ha, ht]
  have hz : constantCoeff (f (D.z n i)) ≠ 0 := by
    have he : constantCoeff (f (D.z n i)) ^ n =
        (constantCoeff.comp (f.comp (algebraMap K _))) (D.a i) := by
      rw [← map_pow, ← map_pow, z_pow]
      simp [rhs, h₀, zero_pow (NeZero.ne n)]
    intro h
    apply (constantCoeff.comp (f.comp (algebraMap K _))).injective.ne (D.ne i)
    rw [← he, map_zero, h, zero_pow (NeZero.ne n)]
  have he := geom_sum₂_mul (f (D.z n i)) (g (D.z n i)) n
  rw [hp, sub_self] at he
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp he).resolve_left ?_
  intro h
  have hh := congrArg (constantCoeff (R := K)) h
  simp only [map_sum, map_mul, map_pow, ← hc, geom_sum₂_self, map_zero] at hh
  exact (mul_ne_zero hn (pow_ne_zero _ hz)) hh

end Langlands.Endoscopy.Weighted.DiagonalChart
