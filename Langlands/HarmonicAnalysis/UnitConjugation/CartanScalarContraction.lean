import Langlands.HarmonicAnalysis.UnitConjugation.CartanScalarCoordinates
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitChange
import Mathlib.Analysis.Normed.Group.Ultra

/-! # Scalar contraction across a cut in orthogonal idempotents -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open IdempotentCentralizer

universe u v w

section Corners

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A]
  {I : Type w} [Fintype I] {p : I → A} (hp : CompleteOrthogonalIdempotents p)

theorem idempotentScalarUnits_conj (t : I → Fˣ) (x : A) :
    conjugationLinearEquiv F (idempotentScalarUnits F hp t) x =
      ∑ i, ∑ j, (((t i * (t j)⁻¹ : Fˣ) : F)) • (p i * x * p j) := by
  rw [conjugationLinearEquiv_apply, ← map_inv, idempotentScalarUnits_val, idempotentScalarUnits_val]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, Pi.inv_apply, Units.val_mul,
    mul_comm]

theorem idempotentScalarUnits_commute_of_corner (t : I → Fˣ) (x : A)
    (h : ∀ i j, p i * x * p j ≠ 0 → t i = t j) :
    Commute (idempotentScalarUnits F hp t : A) x := by
  let a := idempotentScalarUnits F hp t
  have hx : conjugationLinearEquiv F a x = x := by
    rw [idempotentScalarUnits_conj]
    calc
      _ = ∑ i, ∑ j, p i * x * p j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hzero : p i * x * p j = 0
        · rw [hzero, smul_zero]
        · rw [h i j hzero, mul_inv_cancel, Units.val_one, one_smul]
      _ = x := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hp.complete, one_mul, mul_one]
  change (a : A) * x = x * (a : A)
  calc
    _ = conjugationLinearEquiv F a x * (a : A) := by
      simp only [conjugationLinearEquiv_apply, mul_assoc, Units.inv_mul, mul_one]
    _ = _ := congrArg (· * (a : A)) hx

variable [DecidableEq I]

include hp in
private theorem idem_mul_cut (s : Finset I) (i : I) :
    p i * (∑ j ∈ s, p j) = if i ∈ s then p i else 0 := by
  split_ifs with hi
  · exact hp.toOrthogonalIdempotents.mul_sum_of_mem hi
  · exact hp.toOrthogonalIdempotents.mul_sum_of_notMem hi

include hp in
private theorem cut_mul_idem (s : Finset I) (j : I) :
    (∑ i ∈ s, p i) * p j = if j ∈ s then p j else 0 := by
  rw [Finset.sum_mul]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j hj]
    · exact (hp.idem j).eq
    · exact fun i _ h => hp.ortho h
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi => hp.ortho (fun h => hj (h ▸ hi))

include hp in
theorem block_eq_zero_of_central_cut (s : Finset I)
    (hC : (∑ i ∈ s, p i) ∈ Subalgebra.center F A) (x : A) {i j : I}
    (h : (i ∈ s ∧ j ∉ s) ∨ (j ∈ s ∧ i ∉ s)) : p i * x * p j = 0 := by
  let e := ∑ i ∈ s, p i
  have hEq : (p i * x * p j) * e = e * (p i * x * p j) :=
    Subalgebra.mem_center_iff.mp hC _
  have hL : e * (p i * x * p j) = (if i ∈ s then p i else 0) * x * p j := by
    rw [← cut_mul_idem hp s]
    simp only [e, mul_assoc]
  have hR : (p i * x * p j) * e = p i * x * (if j ∈ s then p j else 0) := by
    rw [← idem_mul_cut hp s, mul_assoc (p i * x)]
  rw [hL, hR] at hEq
  rcases h with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · simpa only [ite_eq_left hi, ite_eq_right hj, mul_zero] using hEq.symm
  · simpa only [ite_eq_left hj, ite_eq_right hi, zero_mul] using hEq

theorem idempotentScalarUnits_mem_levi (s : Finset I) (t : I → Fˣ) :
    idempotentScalarUnits F hp t ∈ leviUnits F (e := ∑ i ∈ s, p i) := by
  let e := ∑ i ∈ s, p i
  let g := idempotentScalarUnits F hp t
  have hpc (i : I) : Commute (p i) e :=
    (idem_mul_cut hp s i).trans (cut_mul_idem hp s i).symm
  have hMem (w : I → Fˣ) :
      (idempotentScalarUnits F hp w : A) ∈ Subalgebra.centralizer F {e} := by
    refine (mem_centralizer_singleton_iff F).2 ?_
    rw [idempotentScalarUnits_val]
    exact (Commute.sum_left Finset.univ _ e fun i _ => (hpc i).smul_left (w i : F)).symm
  let a : Subalgebra.centralizer F {e} := ⟨g.val, hMem t⟩
  let b : Subalgebra.centralizer F {e} := ⟨(g⁻¹ : Aˣ).val, by
    rw [← map_inv]
    exact hMem t⁻¹⟩
  exact ⟨⟨a, b, Subtype.ext g.val_inv, Subtype.ext g.inv_val⟩, Units.ext rfl⟩

include hp in
private theorem block_eq_zero_of_upperCorner (s : Finset I) {x : A}
    (hx : x ∈ offDiagonalCorner F (∑ i ∈ s, p i)) {i j : I}
    (h : ¬ (i ∈ s ∧ j ∉ s)) : p i * x * p j = 0 := by
  obtain ⟨w, rfl⟩ := hx
  let e := ∑ i ∈ s, p i
  change p i * (e * w * (1 - e)) * p j = _
  have hAssoc : p i * (e * w * (1 - e)) * p j =
      (p i * e) * w * ((1 - e) * p j) := by simp only [mul_assoc]
  rw [hAssoc, idem_mul_cut hp s, sub_mul, one_mul, cut_mul_idem hp s]
  by_cases hi : i ∈ s
  · have hj : j ∈ s := not_not.mp (fun hj => h ⟨hi, hj⟩)
    simp only [ite_eq_left hi, ite_eq_left hj, sub_self, mul_zero]
  · simp only [ite_eq_right hi, zero_mul]

end Corners

section Norm

variable (F : Type u) [NontriviallyNormedField F] {A : Type v} [NormedRing A]
  [NormedAlgebra F A] [IsUltrametricDist A] {I : Type w} [Fintype I] [DecidableEq I]
  {p : I → A} (hp : CompleteOrthogonalIdempotents p)

/-- An upper bound on cross-cut scalar ratios gives inverse contraction on
the upper corner and forward contraction on the lower corner. -/
def CartanScalarContractionStatement
    (F : Type u) [NontriviallyNormedField F] {A : Type v} [NormedRing A] [NormedAlgebra F A]
    [IsUltrametricDist A] {I : Type w} [Fintype I] [DecidableEq I] {p : I → A}
    (hp : CompleteOrthogonalIdempotents p) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Finset I) (t : I → Fˣ) (δ : ℝ), 0 ≤ δ →
    (∀ i ∈ s, ∀ j ∉ s, ‖((((t i)⁻¹ * t j : Fˣ) : F))‖ ≤ δ) →
    let e := ∑ i ∈ s, p i
    let a := idempotentScalarUnits F hp t
    (∀ z : offDiagonalCorner F e, ‖conjugationLinearEquiv F a⁻¹ (z : A)‖ ≤ C * δ * ‖z‖) ∧
    (∀ z : offDiagonalCorner F (1 - e), ‖conjugationLinearEquiv F a (z : A)‖ ≤ C * δ * ‖z‖)

theorem cartanScalarContraction : CartanScalarContractionStatement F hp := by
  let P : ℝ := 1 + ∑ i, ‖p i‖
  have hP : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg (p i))
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hpi (i : I) : ‖p i‖ ≤ P :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hBound (s : Finset I) (t : I → Fˣ) (δ : ℝ) (hδ : 0 ≤ δ)
      (ht : ∀ i ∈ s, ∀ j ∉ s, ‖((((t i)⁻¹ * t j : Fˣ) : F))‖ ≤ δ)
      (x : A) (hx : x ∈ offDiagonalCorner F (∑ i ∈ s, p i)) :
      ‖conjugationLinearEquiv F (idempotentScalarUnits F hp t)⁻¹ x‖ ≤ P ^ 2 * δ * ‖x‖ := by
    rw [← map_inv, idempotentScalarUnits_conj]
    have h0 : 0 ≤ P ^ 2 * δ * ‖x‖ := by positivity
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
    intro i _
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
    intro j _
    by_cases hij : i ∈ s ∧ j ∉ s
    · simp only [Pi.inv_apply, inv_inv]
      have hBlock : ‖p i * x * p j‖ ≤ P ^ 2 * ‖x‖ := by
        calc
          _ ≤ (‖p i‖ * ‖x‖) * ‖p j‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (P * ‖x‖) * P :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hpi i) (norm_nonneg _))
              (hpi j) (norm_nonneg _) (mul_nonneg hP0 (norm_nonneg _))
          _ = _ := by ring
      calc
        _ ≤ ‖((((t i)⁻¹ * t j : Fˣ) : F))‖ * ‖p i * x * p j‖ := norm_smul_le _ _
        _ ≤ δ * (P ^ 2 * ‖x‖) :=
          mul_le_mul (ht i hij.1 j hij.2) hBlock (norm_nonneg _) hδ
        _ = _ := by ring
    · rw [block_eq_zero_of_upperCorner F hp s hx hij, smul_zero, norm_zero]
      exact h0
  refine ⟨P ^ 2, one_le_pow₀ hP, fun s t δ hδ ht => ?_⟩
  constructor
  · intro z
    exact hBound s t δ hδ ht z z.property
  · intro z
    have hCompl : (∑ i ∈ sᶜ, p i) = 1 - ∑ i ∈ s, p i := by
      apply eq_sub_of_add_eq
      rw [Finset.sum_compl_add_sum, hp.complete]
    have ht' : ∀ i ∈ sᶜ, ∀ j ∉ sᶜ, ‖((((t⁻¹ i)⁻¹ * t⁻¹ j : Fˣ) : F))‖ ≤ δ := by
      intro i hi j hj
      simp only [Finset.mem_compl, not_not] at hi hj
      simpa only [Pi.inv_apply, inv_inv, mul_comm] using ht j hj i hi
    have hz : (z : A) ∈ offDiagonalCorner F (∑ i ∈ sᶜ, p i) := hCompl.symm ▸ z.property
    change ‖conjugationLinearEquiv F (idempotentScalarUnits F hp t) (z : A)‖ ≤ P ^ 2 * δ * ‖(z : A)‖
    simpa only [map_inv, inv_inv] using hBound sᶜ t⁻¹ δ hδ ht' z hz

end Norm

end Langlands.HarmonicAnalysis.UnitConjugation
