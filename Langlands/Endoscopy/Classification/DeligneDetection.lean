import Langlands.Endoscopy.Parameter.LocalGL
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-! # Detection of the trivial action by traces on four elements -/

noncomputable section
namespace Langlands.Endoscopy.Classification.DeligneDetection
open Parameter Matrix.SpecialLinearGroup

/-- Generator of a cyclic subgroup of order four. -/
def t : SL₂ := ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two]⟩

lemma t_four : t ^ 4 = 1 := by
  have ht : t ^ 2 = -1 := by
    apply Subtype.ext
    rw [sq]
    change t.val * t.val = -(1 : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [t, Matrix.mul_apply, Fin.sum_univ_two]
  rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, ht, neg_sq, one_pow]

lemma t_root {i j : Fin 2} (h : i ≠ j) (a : ℂ) :
    t * transvection h a = transvection h (-a) * t := by
  apply Subtype.ext
  change t.val * (transvection h a).val = (transvection h (-a)).val * t.val
  rw [transvection_coe, transvection_coe]
  ext k l
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals fin_cases k <;> fin_cases l <;>
    simp [t, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.single_apply, mul_comm]

lemma kill {G : Type*} [Group G] (ρ : SL₂ →* G) (h : ρ t = 1) (g : SL₂) : ρ g = 1 := by
  refine Matrix.SL2.transvection_induction (fun k => ρ k = 1) ?_ ?_ g
  · intro i j hij a
    have e := congrArg ρ (t_root hij (a/2))
    rw [map_mul, map_mul, h, one_mul, mul_one] at e
    rw [← add_halves a, transvection_add, map_mul]
    refine (congrArg (ρ (transvection hij (a/2)) * ·) e).trans ?_
    rw [← map_mul, transvection_mul_neg, map_one]
  · intro A B hA hB
    rw [map_mul, hA, hB, one_mul]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Average of the first four powers, starting with the identity. -/
def avg (T : Module.End ℂ V) := (4 : ℂ)⁻¹ • (1 + T + T ^ 2 + T ^ 3)

lemma fixed (T : Module.End ℂ V) (h : T ^ 4 = 1) : T * avg T = avg T := by
  unfold avg
  rw [mul_smul_comm, mul_add, mul_add, mul_add, mul_one, ← sq,
    ← pow_succ', ← pow_succ', h]
  ac_rfl

lemma idem (T : Module.End ℂ V) (h : T ^ 4 = 1) : IsIdempotentElem (avg T) := by
  have hk (n : ℕ) : T ^ n * avg T = avg T := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, fixed T h, ih]
  change ((4 : ℂ)⁻¹ • (1 + T + T ^ 2 + T ^ 3)) * avg T = avg T
  rw [smul_mul_assoc, add_mul, add_mul, add_mul, one_mul, fixed T h, hk, hk]
  module

lemma avg_eq (T : Module.End ℂ V) (h : T ^ 4 = 1) : avg T = 1 ↔ T = 1 := by
  constructor
  · intro he
    simpa [he] using fixed T h
  · rintro rfl
    simp only [avg, one_pow]
    module

variable {n : ℕ} (ρ : SL₂ →* ComplexGL n)

/-- Dimension of the complementary summand to the fixed vectors for `t`. -/
def defect : ℕ :=
  Module.finrank ℂ (LinearMap.range (1 - avg (Matrix.toLin' (ρ t).val)))

lemma pow_eq (k : ℕ) :
    (Matrix.toLin' (ρ t).val) ^ k = Matrix.toLin' (ρ (t ^ k)).val := by
  rw [map_pow, Units.val_pow_eq_pow_val, Matrix.toLin'_pow]

lemma four : Matrix.toLin' (ρ t).val ^ 4 = 1 := by
  rw [pow_eq, t_four, map_one, Units.val_one, Matrix.toLin'_one]
  rfl

lemma defect_eq : (defect ρ : ℂ) =
    LinearMap.trace ℂ _ (1 - avg (Matrix.toLin' (ρ t).val)) :=
  (LinearMap.IsIdempotentElem.isProj_range _ (idem _ (four ρ)).one_sub).trace.symm

lemma defect_zero : defect ρ = 0 ↔ ∀ g, ρ g = 1 := by
  rw [← Nat.cast_eq_zero (R := ℂ), defect_eq,
    LinearMap.IsIdempotentElem.trace_eq_zero_iff (idem _ (four ρ)).one_sub,
    sub_eq_zero, eq_comm, avg_eq _ (four ρ)]
  refine ⟨fun h => kill ρ ?_, fun h => ?_⟩
  · apply Units.ext
    apply Matrix.toLin'.injective
    rw [h, Units.val_one, Matrix.toLin'_one]
    rfl
  · rw [h t, Units.val_one, Matrix.toLin'_one]
    rfl

lemma defect_trace : (defect ρ : ℂ) = Matrix.trace (ρ 1).val - (4 : ℂ)⁻¹ *
    (Matrix.trace (ρ 1).val + Matrix.trace (ρ t).val + Matrix.trace (ρ (t ^ 2)).val +
      Matrix.trace (ρ (t ^ 3)).val) := by
  have he : (1 : Module.End ℂ (Fin n → ℂ)) = Matrix.toLin' (ρ 1).val := by
    rw [map_one, Units.val_one, Matrix.toLin'_one]
    rfl
  rw [defect_eq, avg, pow_eq, pow_eq, he, map_sub, map_smul, smul_eq_mul,
    map_add, map_add, map_add]
  simp only [Matrix.trace_toLin'_eq]

variable {α : Type*} {dim : α → ℕ} (σ : ∀ b, SL₂ →* ComplexGL (dim b))

lemma defect_sum (M : Multiset α) :
    (↑(M.map fun b => defect (σ b)).sum : ℂ) =
      let χ := fun g => (M.map fun b => Matrix.trace (σ b g).val).sum
      χ 1 - (4 : ℂ)⁻¹ * (χ 1 + χ t + χ (t ^ 2) + χ (t ^ 3)) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih, defect_trace]
    ring

/-- Triviality passes in both directions through a trace presentation by blocks. -/
theorem trivial_iff (M : Multiset α)
    (he : ∀ g, Matrix.trace (ρ g).val = (M.map fun b => Matrix.trace (σ b g).val).sum) :
    (∀ g, ρ g = 1) ↔ ∀ b ∈ M, ∀ g, σ b g = 1 := by
  have h : defect ρ = (M.map fun b => defect (σ b)).sum := by
    apply Nat.cast_injective (R := ℂ)
    rw [defect_trace, defect_sum]
    simp only [he]
  rw [← defect_zero, h, Multiset.sum_eq_zero_iff]
  constructor
  · exact fun hs b hb => (defect_zero _).mp (hs _ (Multiset.mem_map.mpr ⟨b, hb, rfl⟩))
  · intro hs k hk
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hk
    exact (defect_zero _).mpr (hs b hb)

end Langlands.Endoscopy.Classification.DeligneDetection
