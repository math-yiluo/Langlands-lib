import Langlands.Representation.GodementJacquet.RealMatrixHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentPairDeterminantWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockDeterminantSection

/-!
# Open-cell continuation with the segment boundary factors

For two determinant-character blocks with the smaller block below, the
compact test continuation gives the boundary-regularized open-cell integral
at center parameters `(0, -u)`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.GodementJacquet
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open Langlands.Global.RankinSelbergGlobal.ComplexTateProduct
open Langlands.LocalFactor.Archimedean
open Langlands.RankinSelberg.GLDeterminantDensity
open Complex (Gammaℝ)

variable {K : Type} [RCLike K] [MeasurableSpace K] {r t : ℕ}

local notation "Sq[" n "]" => Matrix (Fin n) (Fin n) K
local notation "S" => Sq[(r + 1) + (t + 1)]
local notation "X₀" => Matrix (Fin (t + 1)) (Fin (r + 1)) K
local notation "B" => blockShape r t
local notation "G" => GeneralLinear (r + t + 2) K
local notation "e" => GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)

local instance segmentPairGLMeasurable (n : ℕ) :
    MeasurableSpace (GeneralLinear n K) := borel _

variable (r t) in
/-- Boundary-regularized continuation in the difference of the center
parameters for a two-block determinant-character section. -/
def SegmentPairOpenCellContinuationFor (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ) : Prop :=
  t ≤ r → ∀ (ρ : Measure X₀) [ρ.IsAddHaarMeasure] [SFinite ρ]
    (g : G) (f : ℂ → G → ℂ),
    let α := twistUnitCharacter p (((t : ℂ) + 1) / 2)
    let β := fun u : ℂ => twistUnitCharacter q (-u - ((r : ℂ) + 1) / 2)
    ContDiffOn ℝ ∞ (fun z : ℂ × S => unitsExtension (fun M => f z.1 ((e).symm M)) z.2)
      (univ ×ˢ {M | IsUnit M}) →
    (∀ h, Differentiable ℂ (fun u => f u h)) →
    (∀ u (b : (B).parabolic K) (h : G), f u (b.val * h) =
      (α (determinant ((B).leviProjection K b (0 : Fin 2))) : ℂ) *
        (β u (determinant ((B).leviProjection K b (1 : Fin 2))) : ℂ) * f u h) →
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ u, 0 < (segmentPairDeterminantExponent r t (u + shift)).re →
        Integrable (fun X => f u (openCellWeyl K r t * openCellUnipotent K r t X * g)) ρ ∧
        H u = segmentPairRegularizer D r t u *
          ∫ X, f u (openCellWeyl K r t * openCellUnipotent K r t X * g) ∂ρ

/-- The boundary continuation for real sign and complex angular characters. -/
def SegmentPairOpenCellContinuationStatement : Prop :=
  (∀ (p q : RealCharacterData) (r t : ℕ),
    SegmentPairOpenCellContinuationFor r t p.character.toMonoidHom q.character.toMonoidHom
      (p.exponent - q.exponent) (realPairKernel (.character p) (.character q))) ∧
  (∀ (p q : ComplexCharacterData) (r t : ℕ),
    SegmentPairOpenCellContinuationFor r t p.character.toMonoidHom q.character.toMonoidHom
      (p.exponent - q.exponent) (complexPairKernel p q))

set_option maxHeartbeats 600000 in
omit [MeasurableSpace K] in
private theorem contDiffOn_detUnitCharacter (p : Kˣ →* ℂˣ) (ψ : K → ℂ)
    (hp : ∀ a : Kˣ, (p a : ℂ) = ψ a)
    (hψ : ∀ a : K, a ≠ 0 → ContDiffAt ℝ ∞ ψ a) :
    ContDiffOn ℝ ∞ (unitsExtension (fun M => (p (determinant ((e).symm M)) : ℂ)))
      {M | IsUnit M} := by
  have hcomp : ContDiffOn ℝ ∞ (fun M : S => ψ M.det) {M | IsUnit M} := by
    rintro M ⟨M, rfl⟩
    have hdet : ContDiff ℝ ∞ (fun M : S => M.det) := by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_prod fun i _ =>
          (Matrix.entryLinearMap ℝ K (σ i) i).toContinuousLinearMap.contDiff)
    have hne : M.val.det ≠ 0 := (determinant M).ne_zero
    exact ((hψ M.val.det hne).comp (M.val : S) hdet.contDiffAt).contDiffWithinAt
  apply hcomp.congr
  rintro M ⟨M, rfl⟩
  rw [unitsExtension_val, hp]
  congr 1
  exact Matrix.det_submatrix_equiv_self (twoBlockRowIndex r t) M.val

set_option maxHeartbeats 1300000 in
variable (r t) in
private theorem continuation_of_weight (χ : K →*₀ ℝ≥0)
    (w : (b : ℕ) → ℂ → Sq[b] → ℂ) (N : ℕ → ℂ → ℂ)
    (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ)
    (hrect : RectangularDeterminantTestFamilyFor χ w N)
    (hweights : SegmentPairDeterminantWeightsFor χ w N p q shift D)
    (hhaar : ∀ (b : ℕ), ∃ (μ : Measure (Sq[b])) (_ : μ.IsAddHaarMeasure),
      (weightedRestriction b χ μ).IsHaarMeasure ∧
      (weightedRestriction b χ μ).IsMulRightInvariant)
    (hsm : ∀ s : ℂ, ∃ ψ : K → ℂ,
      (∀ a : Kˣ, (twistUnitCharacter p s a : ℂ) = ψ a) ∧
      (∀ a : K, a ≠ 0 → ContDiffAt ℝ ∞ ψ a)) :
    SegmentPairOpenCellContinuationFor r t p q shift D := by
  intro hrt ρ hρ hρs g f α β hf hhol hpar
  let z (u : ℂ) := segmentPairDeterminantExponent r t (u + shift)
  have hz : Differentiable ℂ z :=
    ((differentiable_id.add_const shift).sub_const _).sub_const 1
  obtain ⟨μ, hμ, hη, hηr⟩ := hhaar (t + 1)
  obtain ⟨ψ, hp, hψ⟩ := hsm (((t : ℂ) + 1) / 2)
  have hα := contDiffOn_detUnitCharacter (r := r) (t := t) α ψ hp hψ
  have hw (u : ℂ) (_ : 0 < (z u).re) (A : GeneralLinear (t + 1) K) :
      (↑(χ A.val.det ^ (t + 1 + (r + 1))) : ℂ) *
        (((β u (determinant A) : ℂ) / (α (determinant A) : ℂ)) * w (t + 1) (z u) A.val) = 1 := by
    simpa only [z, α, β, zero_add, zero_sub, neg_neg] using hweights.1 r t 0 (-u) A
  obtain ⟨H, hH, hvalue⟩ := twoBlockDeterminantSection (K := K) r t χ w N hrect μ ρ hη hηr
    g z α β f hz hf hα hhol hpar hw
  refine ⟨H, hH, fun u hu => ?_⟩
  simpa only [z, hweights.2 r t hrt] using hvalue u hu

private theorem realTwist_eq (p : RealCharacterData) (s : ℂ) (a : ℝˣ) :
    (twistUnitCharacter p.character.toMonoidHom s a : ℂ) =
      RealJacquetFrobenius.charFun p.parity (p.exponent + s) a := by
  have ha : ((|(a : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
  rw [twistUnitCharacter_apply, normalizedAbsUnits_apply, Module.finrank_self, pow_one,
    Real.norm_eq_abs, RealJacquetFrobenius.charFun, Complex.cpow_add _ _ ha, ← mul_assoc]
  exact congrArg (fun z : ℂ => z * ((|(a : ℝ)| : ℝ) : ℂ) ^ s) (p.character_eq a)

private theorem complexTwist_eq (p : ComplexCharacterData) (s : ℂ) (a : ℂˣ) :
    (twistUnitCharacter p.character.toMonoidHom s a : ℂ) =
      borelFactor p.weight (2 * (p.exponent + s)) a := by
  have ha : (‖(a : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
  have harg : ((‖(a : ℂ)‖ : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (norm_nonneg _)
  have hpow : (‖(a : ℂ)‖ : ℂ) ^ (2 * s) = (↑(‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_ofNat_mul'
      (by rw [harg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [harg, mul_zero]; exact Real.pi_pos.le), ← Complex.ofReal_pow]
  rw [twistUnitCharacter_apply, normalizedAbsUnits_apply, Complex.finrank_real_complex, ← hpow,
    borelFactor_eq_cpow _ _ a.ne_zero, mul_add, Complex.cpow_add _ _ ha, ← mul_assoc]
  exact congrArg (fun z : ℂ => z * (‖(a : ℂ)‖ : ℂ) ^ (2 * s)) (p.character_eq a)

theorem segmentPairOpenCellContinuation : SegmentPairOpenCellContinuationStatement := by
  constructor
  · intro p q r t
    let d := p.mul q.inverse
    refine continuation_of_weight r t _ _ _ _ _ _ _
      (rectangularDeterminantTestFamily.1 d.parity)
      (segmentPairDeterminantWeights.1 p q) ?_ ?_
    · intro b
      let μ : Measure (Matrix (Fin b) (Fin b) ℝ) :=
        (Measure.addHaar : Measure (Fin b → Fin b → ℝ))
      have hμ : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _
      obtain ⟨h₁, h₂⟩ := realMatrixHaar b μ
      exact ⟨μ, hμ, h₁, h₂⟩
    · exact fun s => ⟨_, realTwist_eq p s, fun _ => RealJacquetFrobenius.contDiffAt_charFun _ _⟩
  · intro p q r t
    let d := p.mul q.inverse
    refine continuation_of_weight r t _ _ _ _ _ _ _
      (rectangularDeterminantTestFamily.2 d.weight)
      (segmentPairDeterminantWeights.2 p q) ?_ ?_
    · intro b
      let μ : Measure (Matrix (Fin b) (Fin b) ℂ) :=
        (Measure.addHaar : Measure (Fin b → Fin b → ℂ))
      have hμ : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _
      exact ⟨μ, hμ, complexMatrixHaar_isHaar b μ,
        complexMatrixHaar_isMulRightInvariant b μ⟩
    · exact fun s => ⟨_, complexTwist_eq p s, fun _ => contDiffAt_borelFactor _ _⟩

end Langlands.NormalizedIntertwining.Archimedean
