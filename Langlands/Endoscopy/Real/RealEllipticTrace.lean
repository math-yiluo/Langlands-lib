import Langlands.Endoscopy.Real.RealEllipticRadical
import Mathlib.LinearAlgebra.Trace

/-! # Trace on the two unipotent subgroups of the Clifford spin group -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticFiltration Langlands.QuadraticForm

variable {m : ℕ} {d : Index m → ℤ}

/-- Trace of left multiplication on the full Clifford algebra. -/
def regularTrace (m : ℕ) : Cl m →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ (Cl m)).comp (Algebra.lmul ℂ (Cl m)).toLinearMap

theorem regularTrace_mul (x y : Cl m) :
    regularTrace m (x * y) = regularTrace m (y * x) := by
  simp only [regularTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact LinearMap.trace_mul_comm _ _ _

theorem regularTrace_ne (m : ℕ) : regularTrace m 1 ≠ 0 := by
  let : Module.Finite ℂ (Cl m) := Module.Finite.of_basis
    (cliffordOrthogonalBasis (quad m) (Module.finBasis ℂ (Space m ℂ)))
  simp only [regularTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    LinearMap.trace_one]
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

/-- Sum of plane idempotents weighted by the degrees of the left indices. -/
def gradingElement (d : Index m → ℤ) : Cl m :=
  ∑ i : Half m, (d (.inl i) : ℂ) • plane i

theorem grading_gen (hs : ∀ i, d i.swap = -d i) (k : Index m) :
    gradingElement d * gen k - gen k * gradingElement d = (d k : ℂ) • gen k := by
  simp only [gradingElement, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    smul_mul_assoc, mul_smul_comm, ← smul_sub]
  cases k with
  | inl k =>
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _), plane_left, left_plane, sub_zero]
    intro j _ h
    rw [(plane_gen (i := j) (k := .inl k) (by simp [h]) (by simp)).eq, sub_self, smul_zero]
  | inr k =>
    have hk : d (.inr k) = -d (.inl k) := hs (.inl k)
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _), plane_right, right_plane,
      zero_sub, hk, Int.cast_neg, neg_smul, smul_neg]
    intro j _ h
    rw [(plane_gen (i := j) (k := .inr k) (by simp) (by simp [h])).eq, sub_self, smul_zero]

theorem grading_mul {x y : Cl m} {p q : ℤ}
    (hx : gradingElement d * x - x * gradingElement d = (p : ℂ) • x)
    (hy : gradingElement d * y - y * gradingElement d = (q : ℂ) • y) :
    gradingElement d * (x*y) - x*y * gradingElement d = ((p+q : ℤ) : ℂ) • (x*y) := by
  rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← hx, ← hy]
  noncomm_ring

theorem regularTrace_zero {x : Cl m} {p : ℤ} (hp : 0 < p)
    (hx : gradingElement d * x - x * gradingElement d = (p : ℂ) • x) :
    regularTrace m x = 0 := by
  have h := congrArg (regularTrace m) hx
  rw [map_sub, regularTrace_mul, sub_self, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr hp.ne')

theorem regularTrace_radical (hs : ∀ i, d i.swap = -d i) {g : Spin m} (hg : g ∈ radical d) :
    regularTrace m (CliffordSpinLift.unit (quad m) g) = regularTrace m 1 := by
  let P (a : Spin m) := ∀ (x : Cl m) (p : ℤ), 0 ≤ p →
    gradingElement d * x - x * gradingElement d = (p : ℂ) • x →
    regularTrace m (x * CliffordSpinLift.unit (quad m) a) = regularTrace m x
  have h : P g := by
    refine radical_induction (P := P) ?_ ?_ hg
    · intro x p hp hx
      simp
    intro i j hij hd z a ha x p hp hx
    have ht := grading_mul hx (grading_mul (grading_gen hs i) (grading_gen hs j.swap))
    have hpos : 0 < p + (d i + d j.swap) := by rw [hs]; omega
    rw [map_mul (CliffordSpinLift.unit (quad m)), Units.val_mul, unit_shear, ← mul_assoc, mul_add, mul_one,
      mul_smul_comm, add_mul, smul_mul_assoc, map_add, map_smul, ha x p hp hx,
      ha (x * blade i j) _ hpos.le ht, regularTrace_zero (x := x * blade i j) hpos ht, smul_zero, add_zero]
  simpa using h 1 0 le_rfl (by simp)

theorem regularTrace_conj (a b : Spin m) :
    regularTrace m (CliffordSpinLift.unit (quad m) (b⁻¹ * a * b)) =
      regularTrace m (CliffordSpinLift.unit (quad m) a) := by
  rw [map_mul (CliffordSpinLift.unit (quad m)), Units.val_mul, regularTrace_mul,
    ← Units.val_mul, ← map_mul, mul_inv_cancel_left]

theorem trace_lift_unique {a b : Spin m} (hv : vector m a = vector m b)
    (ha : regularTrace m (CliffordSpinLift.unit (quad m) a) = regularTrace m 1)
    (hb : regularTrace m (CliffordSpinLift.unit (quad m) b) = regularTrace m 1) : a = b := by
  have h : vector m (a * b⁻¹) = 1 := by rw [map_mul, hv, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨z, hz⟩ := (kernel _).mp h
  have he : a = CliffordSpinLift.scalar (quad m) z * b := (eq_mul_inv_iff_mul_eq.mp hz).symm
  rw [he, map_mul (CliffordSpinLift.unit (quad m)), Units.val_mul, CliffordSpinLift.unit_scalar,
    ← Algebra.smul_def, map_smul, smul_eq_mul, hb] at ha
  have hone : (z.val : ℂ) = 1 := mul_right_cancel₀ (regularTrace_ne m) (ha.trans (one_mul _).symm)
  have : z = 1 := Subtype.ext (Units.ext hone)
  rw [he, this, map_one, one_mul]

theorem radical_kernel (hs : ∀ i, d i.swap = -d i) {g : Spin m} (hg : g ∈ radical d)
    (hv : vector m g = 1) : g = 1 := by
  exact trace_lift_unique (hv.trans (map_one _).symm) (regularTrace_radical hs hg) (by simp)

end Langlands.Endoscopy.Real.EllipticClifford
