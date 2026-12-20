import Langlands.Covering.KazhdanPatterson.KPTraceSpinBlock

/-! # Sign averaging for general spin-weighted row integrals -/

noncomputable section
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix CliffordAlgebra MeasureTheory Finset
open Langlands.QuadraticForm (cliffordOrthogonalBasis cliffordOrthogonalBasis_apply)
open Langlands.QuadraticForm.CliffordSpinLift

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
attribute [local instance] starRingOfComm

variable {k : ℕ}
local notation "V" => (Fin k → ℝ)
local notation "M" => Matrix (Fin k) (Fin k) ℝ
local notation "Q" => (realSpinForm (k+1))
local notation "B" => (Pi.basisFun ℝ (Fin (k+1)))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "e" => (fun i => ι Q (B i))
local notation "A" => (CliffordAlgebra Q)
local notation "πₛ" => (realCliffordSpinProjection (k+1))
local notation "N" => ((2 : ℝ) ^ (k+1))

variable {x : Fin k → ℝ} {t : ℝ} {s : (Fin k → ℝ) → RealCliffordSpin (k+1)}

/-- Row sign change induced by reflecting coordinate `i` in the bordered matrix. -/
def spinColumnFlip (i : Fin (k+1)) : M := Fin.cases (-1) realSpinReflection i

private theorem reflection_orthogonal {m : ℕ} (i : Fin m) :
    (realSpinReflection i)ᵀ * realSpinReflection i = 1 := by
  rw [show (realSpinReflection i)ᵀ = realSpinReflection i from diagonal_transpose _,
    realSpinReflection_sq]

private theorem flip_orthogonal (i : Fin (k+1)) : (spinColumnFlip i)ᵀ * spinColumnFlip i = 1 := by
  cases i using Fin.cases
  · simp [spinColumnFlip]
  · exact reflection_orthogonal _

private theorem flip_square (i : Fin (k+1)) (w : V) : (spinColumnFlip i *ᵥ w) ^ 2 = w ^ 2 := by
  cases i using Fin.cases
  · simp [spinColumnFlip, neg_mulVec]
  · ext j
    simp [spinColumnFlip, realSpinReflection, mulVec_diagonal, apply_ite (fun z : ℝ => z ^ 2)]

private theorem flip_border (i : Fin (k+1)) (w : V) (hx : ∀ j, 0 < x j) (a : ℝ) :
    realExtendRow a (spinColumnFlip i *ᵥ w) (diagonal x) = realSpinReflection i *
      realExtendRow a w (diagonal x) * (realSpinReflection i)ᵀ := by
  cases i using Fin.cases with
  | zero =>
    rw [realSpinReflection, diagonal_transpose]
    ext b c
    rw [mul_diagonal, diagonal_mul]
    cases b using Fin.cases <;> cases c using Fin.cases <;>
      simp [spinColumnFlip, neg_mulVec, Ne.symm (Fin.succ_ne_zero _)]
  | succ j =>
    have he : realSpinReflection j.succ = realBlock (realSpinReflection j) := by
      ext b c
      cases b using Fin.cases <;> cases c using Fin.cases <;>
        simp [realSpinReflection, realBlock, diagonal_apply, Ne.symm (Fin.succ_ne_zero _)]
    have hm : diagonal x * realSpinReflection j = realSpinReflection j * diagonal x := by
      simp only [realSpinReflection, diagonal_mul_diagonal, mul_comm]
    have h : RealSingularFrames (diagonal x) x (realSpinReflection j) (realSpinReflection j) :=
      ⟨hx, reflection_orthogonal j, reflection_orthogonal j, hm, by rw [diagonal_transpose, hm]⟩
    rw [he]
    exact h.extendRow a w

private theorem IsSpinColumn.flip_unit (hs : IsSpinColumn t x s) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    (i : Fin (k+1)) (w : V) : (unit Q (s (spinColumnFlip i *ᵥ w)) : A) =
      e i * (unit Q (s w) : A) * e i := by
  let f := fun v => spinColumnFlip i *ᵥ v
  have hf : Continuous f := (Matrix.toLin' (spinColumnFlip i)).continuous_of_finiteDimensional
  refine realSpinUnit_reflection i hs.continuous (hs.continuous.comp hf) 0 hs.zero
    (by simp [f, hs.zero]) (fun v => ?_) w
  have hu : IsUnit (realExtendRow t v (diagonal x)) := by
    rw [isUnit_iff_isUnit_det, det_realExtendRow, det_diagonal]
    exact isUnit_iff_ne_zero.mpr (mul_pos ht (prod_pos fun j _ => hx j)).ne'
  have hd := reflection_orthogonal i
  simp only [Function.comp_apply, f, hs.proj, flip_border i v hx t,
    realPolar_orthogonal_mul hd hu hd, Matrix.mul_assoc _ _ (realSpinReflection i), hd, Matrix.mul_one]

/-- Apply a list of coordinate reflections to the row in order. -/
def spinColumnWord : List (Fin (k+1)) → V → V
  | [], w => w
  | i :: l, w => spinColumnWord l (spinColumnFlip i *ᵥ w)

private theorem word_preserves (l : List (Fin (k+1))) :
    MeasurePreserving (spinColumnWord l) volume volume := by
  induction l with
  | nil => exact MeasurePreserving.id _
  | cons i l ih => exact ih.comp (measurePreserving_real_mulVec (flip_orthogonal i))

private theorem word_square (l : List (Fin (k+1))) (w : V) : (spinColumnWord l w) ^ 2 = w ^ 2 := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih => rw [spinColumnWord, ih, flip_square]

private theorem IsSpinColumn.word_unit (hs : IsSpinColumn t x s) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    (l : List (Fin (k+1))) (w : V) : (unit Q (s (spinColumnWord l w)) : A) =
      reverse (l.map e).prod * (unit Q (s w) : A) * (l.map e).prod := by
  induction l generalizing w with
  | nil => simp [spinColumnWord]
  | cons i l ih =>
    rw [spinColumnWord, ih, hs.flip_unit hx ht, List.map_cons, List.prod_cons, reverse.map_mul,
      reverse_ι]
    simp only [mul_assoc]

/-- Average over all subsets of the `k+1` coordinate reflections. -/
def spinColumnAverage (J : V → ℂ) (w : V) : ℂ :=
  N⁻¹ • ∑ S : Finset (Fin (k+1)), J (spinColumnWord S.sort w)

theorem measurable_spinColumnAverage {J : V → ℂ} (hJ : Measurable J) :
    Measurable (spinColumnAverage J) := by
  have hsum : Measurable (fun w : V => ∑ S : Finset (Fin (k+1)), J (spinColumnWord S.sort w)) := by
    apply Finset.measurable_fun_sum
    intro S _
    exact hJ.comp (word_preserves (S.sort (· ≤ ·))).measurable
  exact hsum.const_smul N⁻¹

theorem integral_spinColumnAverage {J : V → ℂ} (hJ : Integrable J) :
    (∫ w, spinColumnAverage J w) = ∫ w, J w := by
  have hi (l : List (Fin (k+1))) : (∫ w, J (spinColumnWord l w)) = ∫ w, J w := by
    have h := word_preserves l
    rw [← integral_map h.measurable.aemeasurable
      (f := J) (by rw [h.map_eq]; exact hJ.aestronglyMeasurable), h.map_eq]
  unfold spinColumnAverage
  rw [integral_smul, integral_finsetSum _ (fun S _ =>
    (word_preserves S.sort).integrable_comp_of_integrable hJ)]
  simp only [hi, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat, inv_smul_smul₀ (by positivity : N ≠ 0)]

private theorem IsSpinColumn.average_eq (hs : IsSpinColumn t x s) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    (p : A →ₗ[ℝ] ℂ) (w : V) (b : ℂ) (c : ℝ) (J : V → ℂ)
    (h : ∀ z : V, z ^ 2 = w ^ 2 → p (unit Q (s z)) * b = c • J z) :
    realSpinTrace (k+1) (s w) • (p 1 * b) = c • spinColumnAverage J w := by
  have he (S : Finset (Fin (k+1))) : c • J (spinColumnWord S.sort w) =
      p (reverse (E S) * (unit Q (s w) : A) * E S) * b := by
    rw [← h _ (word_square (S.sort (· ≤ ·)) w), hs.word_unit hx ht,
      cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal (k+1))]
  rw [spinColumnAverage, smul_comm c, Finset.smul_sum]
  simp only [he, ← sum_mul, ← map_sum, sum_realClifford_conjugate _ _ (involute_unit Q _),
    map_smul, smul_mul_assoc, mul_smul, inv_smul_smul₀ (by positivity : N ≠ 0)]
  rfl

/-- A comparison requiring a relation only at corresponding simple spectra.
The entire right integrand may already include the spin coefficient. -/
theorem integral_spinColumn_weighted {d : V} {a : ℝ} (hd : Function.Injective d)
    (hd0 : ∀ i, 0 < d i) (ha : 0 < a) (hs : IsSpinColumn (a ^ 2) (d ^ 2) s)
    {F J : V → ℂ} (hF : Measurable F) (hJ : Measurable J) (hi : Integrable J)
    (p : A →ₗ[ℝ] ℂ)
    (hFJ : ∀ v w : V, ∀ u : Fin (k+1) → ℝ, StrictMono (u ^ 2) → ∀ L R L' R',
      RealSingularFrames (realExtendRow a v (diagonal d)) u L R →
      RealSingularFrames (realExtendRow (a ^ 2) w (diagonal (d ^ 2))) (u ^ 2) L' R' →
      p (unit Q (s w)) * F v = Real.sqrt (triangularWeight 2 (u ^ 2)) • J w) :
    p 1 * (∫ v, F v) = Real.sqrt (triangularWeight 2 (d ^ 2)) • (∫ w, J w) := by
  let P := a ^ 2 * ∏ i, d i ^ 2
  have ht := sq_pos_of_pos ha
  have hx : Function.Injective (d ^ 2) := injective_pow_pos (by decide : 0 < 2) hd hd0
  have hx0 : ∀ i, 0 < (d ^ 2) i := fun i => sq_pos_of_pos (hd0 i)
  have hp : 0 < P := mul_pos ht (prod_pos fun i _ => hx0 i)
  rw [← integral_const_mul, ← integral_spinColumnAverage hi, ← integral_smul]
  refine integral_real_column_sq hp hx hx0 (measurable_const.mul hF)
    (measurable_const.smul (measurable_spinColumnAverage hJ)) ?_
  intro y hy v w hv hw
  let u := fun j => Real.sqrt (withProduct P y j)
  have hu : ∀ j, 0 < u j := fun j => Real.sqrt_pos.mpr (hy.1 j)
  have hu2 : withProduct P y = u ^ 2 := by
    ext j
    exact (Real.sq_sqrt (hy.1 j).le).symm
  obtain ⟨L, R, h⟩ := exists_realSingularFrames_border (v := v) hd hd0 ha rfl hy hv hu hu2
  rw [← hs.trace_eq (P := P) hx hx0 ht rfl hy hw, ← mul_smul,
    ← Real.sqrt_mul (columnWeight_pos (by decide : 0 < 2) hx0 hy.1).le,
    columnWeight_mul_triangularWeight (by decide : 0 < 2) hx0, hu2]
  refine hs.average_eq hx0 ht p w (F v) _ J (fun z hz => ?_)
  obtain ⟨L', R', h'⟩ := exists_realSingularFrames_border_sq (v := z) hx hx0 ht rfl hy
    (hw.trans hz.symm)
  exact hFJ v z u (hu2 ▸ hy.2.1) L R L' R' h (hu2 ▸ h')

end Langlands.KazhdanPatterson.KPArchRadial
