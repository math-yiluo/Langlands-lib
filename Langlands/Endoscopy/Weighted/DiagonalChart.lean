import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-! # Affine charts of a diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MvPolynomial

universe u v

/-- Coefficients of equations `z i ^ n = a i + b i * t ^ n` with disjoint branch loci. -/
structure DiagonalChart (K : Type u) [Field K] (ι : Type v) where
  a : ι → K
  b : ι → K
  ne : ∀ i, a i ≠ 0
  separate : ∀ ⦃i j⦄, i ≠ j → a i * b j - a j * b i ≠ 0

namespace DiagonalChart
variable {K : Type u} [Field K] {ι : Type v} (D : DiagonalChart K ι) (n : ℕ)

def equation (i : ι) : MvPolynomial (Option ι) K :=
  X (some i) ^ n - (C (D.a i) + C (D.b i) * X none ^ n)

def relations : Ideal (MvPolynomial (Option ι) K) := Ideal.span (Set.range (D.equation n))

/-- The coordinate ring of the chart. -/
abbrev Coord := MvPolynomial (Option ι) K ⧸ D.relations n

def t : D.Coord n := Ideal.Quotient.mk _ (X none)

def z (i : ι) : D.Coord n := Ideal.Quotient.mk _ (X (some i))

variable {B : Type*} [CommRing B] [Algebra K B]

def rhs (x : B) (i : ι) : B := algebraMap K B (D.a i) + algebraMap K B (D.b i) * x ^ n

theorem z_pow (i : ι) : D.z n i ^ n = D.rhs n (D.t n) i := by
  have h : Ideal.Quotient.mk (D.relations n) (D.equation n i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  rw [equation, map_sub, map_pow, map_add, map_mul, map_pow, sub_eq_zero] at h
  exact h

@[ext] theorem hom_ext {f g : D.Coord n →ₐ[K] B} (ht : f (D.t n) = g (D.t n))
    (hz : ∀ i, f (D.z n i) = g (D.z n i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro (_ | i)
  · exact ht
  · exact hz i

/-- Evaluate the coordinates at a solution. -/
def lift (x : B) (y : ι → B) (h : ∀ i, y i ^ n = D.rhs n x i) : D.Coord n →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (aeval (fun i => i.elim x y)) (by
    change D.relations n ≤ RingHom.ker (aeval (R := K) (fun i : Option ι => i.elim x y)).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval (fun j : Option ι => j.elim x y) (D.equation n i) = 0
    simp [equation, h, rhs])

@[simp] theorem lift_t (x : B) (y : ι → B) (h : ∀ i, y i ^ n = D.rhs n x i) :
    D.lift n x y h (D.t n) = x := by
  change aeval (R := K) (fun j : Option ι => j.elim x y) (X none) = x
  simp

@[simp] theorem lift_z (x : B) (y : ι → B) (h : ∀ i, y i ^ n = D.rhs n x i) (i : ι) :
    D.lift n x y h (D.z n i) = y i := by
  change aeval (R := K) (fun j : Option ι => j.elim x y) (X (some i)) = y i
  simp

theorem coprime (x : B) {i j : ι} (hij : i ≠ j) : IsCoprime (D.rhs n x i) (D.rhs n x j) := by
  let c := D.a i * D.b j - D.a j * D.b i
  have h : algebraMap K B c⁻¹ * algebraMap K B c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (D.separate hij), map_one]
  refine ⟨algebraMap K B c⁻¹ * algebraMap K B (D.b j),
    - (algebraMap K B c⁻¹ * algebraMap K B (D.b i)), ?_⟩
  conv_rhs => rw [← h]
  simp only [rhs, c, map_sub, map_mul]
  ring

variable [Finite ι]

instance finitePresentation : Algebra.FinitePresentation K (D.Coord n) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

omit [Algebra K B] [Finite ι] in
private theorem combine (I : Ideal B) (r f : ι → B) (hf : ∀ i, f i ∈ I)
    (hr : ∀ ⦃i j⦄, i ≠ j → IsCoprime (r i) (r j)) (s : Finset ι) :
    ∃ v ∈ I, ∀ i ∈ s, ∃ w ∈ I, v = f i + r i * w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, I.zero_mem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v, hv, h⟩ := ih
    obtain ⟨c, d, he⟩ := IsCoprime.prod_left (s := r) (t := s) (x := r i)
      (fun j hj => hr (by rintro rfl; contradiction))
    refine ⟨v + c * (∏ j ∈ s, r j) * (f i - v),
      I.add_mem hv (I.mul_mem_left _ (I.sub_mem (hf i) hv)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨d * (v - f j), I.mul_mem_left _ (I.sub_mem hv (hf j)), ?_⟩
      linear_combination (f j - v) * he
    · obtain ⟨w, hw, hw'⟩ := h j hj
      obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem r hj
      refine ⟨w + c * b * (f i - v), I.add_mem hw (I.mul_mem_left _ (I.sub_mem (hf i) hv)), ?_⟩
      rw [hb]
      linear_combination hw'

omit [Algebra K B] in
private theorem sq_zero (I : Ideal B) (hI : I ^ 2 = ⊥) {x y : B} (hx : x ∈ I) (hy : y ∈ I) :
    x * y = 0 := by
  have h := Ideal.mul_mem_mul hx hy
  rw [← sq, hI, Ideal.mem_bot] at h
  exact h

omit [Algebra K B] in
private theorem correction_pow (I : Ideal B) (hI : I ^ 2 = ⊥) {x : B} (hx : x ∈ I) (m : ℕ) :
    (1 + x) ^ m = 1 + (m : B) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (m : B) * sq_zero I hI hx hx

omit [Algebra K B] in
private theorem correct (I : Ideal B) (hI : I ^ 2 = ⊥) {m : B} (hm : (n : B) * m = 1)
    (x : B) {v : B} (hv : v ∈ I) :
    (x * (1 + m * v)) ^ n = x ^ n * (1 + v) := by
  rw [mul_pow, correction_pow I hI (I.mul_mem_left m hv), ← mul_assoc, hm, one_mul]

private theorem lift_solutions (hn : (n : K) ≠ 0) (I : Ideal B) (hI : I ^ 2 = ⊥)
    (x : B) (y : ι → B) (h : ∀ i, D.rhs n x i - y i ^ n ∈ I) :
    ∃ x' : B, ∃ y' : ι → B, (∀ i, y' i ^ n = D.rhs n x' i) ∧
      Ideal.Quotient.mk I x' = Ideal.Quotient.mk I x ∧
      ∀ i, Ideal.Quotient.mk I (y' i) = Ideal.Quotient.mk I (y i) := by
  classical
  let _ := Fintype.ofFinite ι
  let m := algebraMap K B (n : K)⁻¹
  have hm : (n : B) * m = 1 := by
    rw [← map_natCast (algebraMap K B) n, ← map_mul, mul_inv_cancel₀ hn, map_one]
  let f := fun i => algebraMap K B (D.a i)⁻¹ * (D.rhs n x i - y i ^ n)
  obtain ⟨v, hv, hv'⟩ := combine I (D.rhs n x) f (fun i => I.mul_mem_left _ (h i))
    (fun _ _ hij => D.coprime n x hij) Finset.univ
  choose w hw he using fun i => hv' i (Finset.mem_univ _)
  let u := fun i => v - algebraMap K B (D.a i) * w i
  have hu (i) : u i ∈ I := I.sub_mem hv (I.mul_mem_left _ (hw i))
  have red (b : B) {c : B} (hc : c ∈ I) :
      Ideal.Quotient.mk I (b * (1 + m * c)) = Ideal.Quotient.mk I b := by
    rw [map_mul, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left m hc),
      add_zero, map_one, mul_one]
  refine ⟨x * (1 + m * v), fun i => y i * (1 + m * u i), ?_, red _ hv, fun i => red _ (hu i)⟩
  intro i
  have hc : algebraMap K B (D.a i) * (v - D.rhs n x i * w i) = D.rhs n x i - y i ^ n := by
    rw [he i, add_sub_cancel_right]
    dsimp only [f]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (D.ne i), map_one, one_mul]
  have hz := sq_zero I hI (h i) (hu i)
  rw [correct n I hI hm _ (hu i), rhs, correct n I hI hm _ hv]
  unfold rhs at hc hz
  dsimp only [u] at hz ⊢
  linear_combination hc - hz

/-- The equations cut out a smooth affine scheme if `n` is invertible in the field. -/
theorem smooth (hn : (n : K) ≠ 0) : Algebra.Smooth K (D.Coord n) := by
  refine ⟨?_, inferInstance⟩
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI f
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (D.t n))
  choose y hy using fun i => Ideal.Quotient.mk_surjective (f (D.z n i))
  have h (i) : D.rhs n x i - y i ^ n ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hy, ← map_pow, z_pow]
    simp only [rhs, map_add, map_mul, map_pow, AlgHom.commutes, hx,
      Ideal.Quotient.mk_algebraMap, sub_self]
  obtain ⟨x', y', hs, ht, hz⟩ := D.lift_solutions n hn I hI x y h
  refine ⟨D.lift n x' y' hs, D.hom_ext n ?_ (fun i => ?_)⟩
  · rw [AlgHom.comp_apply, lift_t]
    exact ht.trans hx
  · rw [AlgHom.comp_apply, lift_z]
    exact (hz i).trans (hy i)

end DiagonalChart
end Langlands.Endoscopy.Weighted
