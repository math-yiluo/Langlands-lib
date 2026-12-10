import Langlands.Representation.GodementJacquet.RowFrameCoordinates
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Units

/-! # The constant Haar integral of a cutoff along the row-frame fibers -/

noncomputable section

set_option autoImplicit false

open Matrix MeasureTheory Set Topology
open scoped ContDiff Matrix

namespace Langlands.GodementJacquet

variable {K : Type*} [RCLike K] {a b : ℕ}

local notation "Sq" => Matrix (Fin (a + b)) (Fin (a + b)) K
local notation "Rect" => Matrix (Fin b) (Fin (a + b)) K
local notation "Q" => Matrix (Fin b) (Fin b) K
local notation "G" => Qˣ

open scoped Matrix.Norms.Operator in
private theorem isInducing_squareUnits : IsInducing (Units.val : G → Q) :=
  Units.isOpenEmbedding_val.isInducing

open scoped Matrix.Norms.Elementwise

/-- The trailing rows of a unitary matrix are an orthonormal frame. -/
theorem rectangularRowGram_trailingBlockRows_of_unitary (k : Sq) (hk : k * kᴴ = 1) :
    rectangularRowGram (trailingBlockRows (a := a) (b := b) k) = 1 := by
  ext i j
  have he := congrArg (fun M : Sq => M (Fin.natAdd a i) (Fin.natAdd a j)) hk
  simpa only [rectangularRowGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    trailingBlockRows, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.natAdd_inj] using he

private theorem isCompact_pullback_on_standard_rows {S : Set Rect} (hS : IsCompact S)
    (hRank : ∀ Y ∈ S, IsUnit (rectangularRowGram Y)) :
    IsCompact {A : G | A.val * trailingBlockRows (1 : Sq) ∈ S} := by
  let Y₀ : Rect := trailingBlockRows (1 : Sq)
  let ι : Q → Rect := fun A => A * Y₀
  let p : Rect → Q := fun Y => Y.submatrix id (Fin.natAdd a)
  have hι : Continuous ι := continuous_id.matrix_mul continuous_const
  have hp : Continuous p := continuous_id.matrix_submatrix _ _
  have he : Function.LeftInverse p ι := by
    intro A
    ext i j
    change (A * Y₀) i (Fin.natAdd a j) = A i j
    simp [Y₀, trailingBlockRows, Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_inj, mul_ite]
  have hcompact : IsCompact (ι ⁻¹' S) := (he.isClosedEmbedding hp hι).isCompact_preimage hS
  have hunit : ι ⁻¹' S ⊆ Set.range (Units.val : G → Q) := by
    intro A hA
    have hG₀ : rectangularRowGram Y₀ = 1 :=
      rectangularRowGram_trailingBlockRows_of_unitary 1 (by simp)
    have hG : rectangularRowGram (ι A) = A * Aᴴ := by
      simp only [ι, rectangularRowGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      change A * (Y₀ * (Y₀ᴴ * Aᴴ)) = A * Aᴴ
      rw [← Matrix.mul_assoc Y₀, ← rectangularRowGram, hG₀, Matrix.one_mul]
    have hD := (Matrix.isUnit_iff_isUnit_det _).mp (hRank (ι A) hA)
    rw [hG, Matrix.det_mul] at hD
    have hU : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Commute.all A.det Aᴴ.det).isUnit_mul_iff.mp hD).1
    exact ⟨hU.unit, hU.unit_spec⟩
  exact isInducing_squareUnits.isCompact_preimage' hcompact hunit

variable (a b) in
/-- A nonnegative smooth compact cutoff whose integral along every full-rank row-frame
fiber is the same positive constant. -/
def RowFrameCutoffAverageFor [MeasurableSpace G] (μ : Measure G) : Prop :=
  ∃ (φ : Rect → ℝ) (C : ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ Y, 0 ≤ φ Y) ∧ (∀ Y ∈ tsupport φ, IsUnit (rectangularRowGram Y)) ∧ 0 < C ∧
    ∀ Y, IsUnit (rectangularRowGram Y) →
      Integrable (fun A : G => φ (A.val * Y)) μ ∧ (∫ A : G, φ (A.val * Y) ∂μ) = C

theorem rowFrameCutoffAverage [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : RowFrameCutoffAverageFor a b μ := by
  obtain ⟨φ, hφsm, hφc, hφ0, hφ1, hφrank, hφU⟩ := rowGramCutoff (K := K) b (a + b)
  let Y₀ : Rect := trailingBlockRows (1 : Sq)
  let f : G → ℝ := fun A => φ (A.val * Y₀)
  have hfcont : Continuous f := hφsm.continuous.comp
    (Units.continuous_val.matrix_mul continuous_const)
  have hfcompact : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_pullback_on_standard_rows hφc hφrank)
    intro A hA
    exact subset_closure hA
  have hfi : Integrable f μ := hfcont.integrable_of_hasCompactSupport hfcompact
  have hf1 : f 1 = 1 := by
    change φ ((1 : Q) * Y₀) = 1
    rw [Matrix.one_mul]
    exact hφ1 _ (rectangularRowGram_trailingBlockRows_of_unitary 1 (by simp))
  let C := ∫ A, f A ∂μ
  have hC : 0 < C := hfcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hfcompact
    (fun A => hφ0 _) (x := 1) (by rw [hf1]; norm_num)
  refine ⟨φ, C, hφsm, hφc, hφ0, hφrank, hC, fun Y hY => ?_⟩
  obtain ⟨A₀, k, hk, hYk⟩ := exists_trailingBlockRows_unitary Y hY
  have hrows : trailingBlockRows k = Y₀ * k := by
    rw [← trailingBlockRows_mul (1 : Sq), Matrix.one_mul]
  have he : (fun A : G => φ (A.val * Y)) = fun A : G => f (A * A₀) := by
    funext A
    rw [hYk, hrows, ← Matrix.mul_assoc A.val, ← Matrix.mul_assoc, hφU _ k hk]
    rfl
  rw [he]
  exact ⟨((measurePreserving_mul_right μ A₀).integrable_comp_emb
    (MeasurableEquiv.mulRight A₀).measurableEmbedding).mpr hfi,
    integral_mul_right_eq_self f A₀⟩

end Langlands.GodementJacquet
