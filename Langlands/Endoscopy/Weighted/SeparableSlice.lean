import Langlands.GroupScheme.Lie.TangentSemisimplicity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Group.Matrix

/-! # Separable matrix equations on centralizer slices -/

noncomputable section

open Polynomial Filter Topology

namespace Langlands.Endoscopy.Weighted.SeparableSlice

variable {F : Type*} [Field F] {n : Type} [Fintype n] [DecidableEq n]

/-- A retraction of the scalar inclusion applied to each coefficient
recovers an annihilating polynomial of the same degree. -/
theorem minpoly_map (E : Type*) [Field E] [Algebra F E] (a : Matrix n n F) :
    (minpoly F a).map (algebraMap F E) = minpoly E (a.map (algebraMap F E)) := by
  let i := algebraMap F E
  have hi : Function.Injective i := i.injective
  have hc : (algebraMap E (Matrix n n E)).comp i =
      i.mapMatrix.comp (algebraMap F (Matrix n n F)) := by
    ext t j k
    by_cases h : j = k <;> simp [h, Matrix.algebraMap_matrix_apply]
  apply minpoly.unique_of_degree_le_degree_minpoly _ _
    ((minpoly.monic (IsIntegral.of_finite F a)).map _)
  · exact (map_aeval_eq_aeval_map hc (minpoly F a) a).symm.trans
      (by rw [minpoly.aeval, map_zero])
  rw [degree_map_eq_of_injective hi]
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.mpr hi)
  have hl (t : F) : L (i t) = t := LinearMap.congr_fun hL t
  let p := minpoly E (a.map i)
  have hp : p.Monic := minpoly.monic (IsIntegral.of_finite E _)
  let q := ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (L (p.coeff j))
  have hq (j : ℕ) : q.coeff j = L (p.coeff j) := by
    by_cases h : j < p.natDegree + 1
    · simp [q, finsetSum_coeff, coeff_monomial, h]
    · simp [q, finsetSum_coeff, coeff_monomial, h, coeff_eq_zero_of_natDegree_lt
        (show p.natDegree < j by omega)]
  have hne : q ≠ 0 := by
    have ht := hq p.natDegree
    rw [hp.coeff_natDegree, ← map_one i, hl] at ht
    intro hz
    simp [hz] at ht
  have hdeg : q.degree ≤ p.degree := by
    refine (degree_le_iff_coeff_zero _ _).mpr fun j hj => ?_
    rw [hq, coeff_eq_zero_of_degree_lt hj, map_zero]
  refine (minpoly.degree_le_of_ne_zero F a hne ?_).trans hdeg
  have hz : aeval (a.map i) p = 0 := minpoly.aeval _ _
  rw [aeval_eq_sum_range] at hz
  ext r s
  have h := congrArg (fun m : Matrix n n E => L (m r s)) hz
  change L ((∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • a.map i ^ j) r s) = L 0 at h
  have hmul (z : E) (t : F) : L (z * i t) = L z * t := by
    rw [mul_comm, mul_comm (L z)]
    simpa only [Algebra.smul_def t z, smul_eq_mul] using L.map_smul t z
  simp only [Matrix.sum_apply, Matrix.smul_apply, ← Matrix.map_pow, Matrix.map_apply,
    smul_eq_mul, map_sum, map_zero, hmul] at h
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_natDegree hdeg))]
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, hq, smul_eq_mul]
    using h

theorem separable_minpoly {a : Matrix n n F}
    (h : GroupScheme.Lie.IsGeometricallySemisimpleMatrix a) :
    (minpoly F a).Separable := by
  rw [← separable_map (algebraMap F (AlgebraicClosure F)), minpoly_map,
    PerfectField.separable_iff_squarefree]
  simpa only [Matrix.minpoly_toLin'] using h.minpoly_squarefree

section Difference

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Divided difference for a twisted commutator that commutes with its
right coefficient. The diagonal value gives the ordinary derivative. -/
theorem difference (a : A) (p : F[X]) :
    ∃ q : A → A, Continuous q ∧ q a = aeval a (derivative p) ∧
      ∀ b y : A, Commute b (a * y - y * b) →
        q b * (a * y - y * b) = aeval a p * y - y * aeval b p := by
  induction p using Polynomial.induction_on with
  | C t =>
    refine ⟨fun _ => 0, continuous_const, by simp, fun b y _ => ?_⟩
    simp only [aeval_C, zero_mul, Algebra.commutes t y, sub_self]
  | add p r hp hr =>
    obtain ⟨q, hq, ha, he⟩ := hp
    obtain ⟨s, hs, hb, hf⟩ := hr
    refine ⟨fun b => q b + s b, hq.add hs, by simp [ha, hb], fun b y h => ?_⟩
    rw [add_mul, he b y h, hf b y h, map_add, map_add, add_mul, mul_add]
    abel
  | monomial m t h =>
    rw [pow_succ, ← mul_assoc]
    obtain ⟨q, hq, ha, he⟩ := h
    let p := C t * X ^ m
    refine ⟨fun b => q b * b + aeval a p, (hq.mul continuous_id).add continuous_const,
      ?_, fun b y hb => ?_⟩
    · simp only [p, ha, derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X]
    · rw [add_mul, mul_assoc, hb.eq, ← mul_assoc, he b y hb]
      simp only [p, map_mul, aeval_X]
      noncomm_ring

end Difference

/-- The intersection of the matrix centralizer of `a` with the
zero locus of `p`. -/
def commutingRoots (a : Matrix n n F) (p : F[X]) : Set (Matrix n n F) :=
  {b | Commute a b ∧ aeval b p = 0}

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

/-- A separable polynomial equation isolates its matrix root among
commuting roots, and the adjoint operator has no nontrivial Jordan
block at zero. -/
theorem rigidity (a : Matrix n n F) {p : F[X]} (hp : p.Separable) (ha : aeval a p = 0) :
    (∀ᶠ b in 𝓝 a, b ∈ commutingRoots a p → a = b) ∧
    ∀ y : Matrix n n F, Commute a (a * y - y * a) → Commute a y := by
  obtain ⟨q, hq, he, hd⟩ := difference a p
  have hu : IsUnit (q a) := by
    obtain ⟨u, v, huv⟩ := hp
    have h := congrArg (aeval a) huv
    simp only [map_add, map_mul, ha, mul_zero, zero_add, map_one, ← he] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one : IsUnit (aeval a v * q a))
  constructor
  · have hn : (q a).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    filter_upwards [(hq.matrix_det.continuousAt.eventually_ne hn)] with b hb hroot
    obtain ⟨h, h'⟩ := hroot
    have hub := (Matrix.isUnit_iff_isUnit_det (q b)).mpr (isUnit_iff_ne_zero.mpr hb)
    apply sub_eq_zero.mp
    apply hub.mul_left_cancel
    have hcomm : Commute b (a * 1 - 1 * b) := by
      simpa only [mul_one, one_mul] using h.symm.sub_right (Commute.refl b)
    simpa only [ha, h', mul_one, one_mul, sub_self, mul_zero] using hd b 1 hcomm
  · intro y hy
    apply sub_eq_zero.mp
    apply hu.mul_left_cancel
    rw [hd a y hy, ha, zero_mul, mul_zero, mul_zero, sub_self]

end Langlands.Endoscopy.Weighted.SeparableSlice
