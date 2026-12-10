import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockOpenCellIntegral

/-!
# Open-cell continuation for two determinant characters

Removing the first complete determinant twist leaves a function of the lower
row frame. The twist is constant in the open-cell integration variable.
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
open Langlands.RankinSelberg.GLDeterminantDensity

variable {K : Type} [RCLike K] [MeasurableSpace K] {r t : ℕ}

local notation "Sq[" n "]" => Matrix (Fin n) (Fin n) K
local notation "S" => Sq[(r + 1) + (t + 1)]
local notation "A₀" => Sq[t + 1]
local notation "X₀" => Matrix (Fin (t + 1)) (Fin (r + 1)) K
local notation "B" => blockShape r t
local notation "G" => Langlands.GeneralLinear (r + t + 2) K
local notation "G₀" => Langlands.GeneralLinear (t + 1) K
local notation "e" => GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)

local instance determinantSectionGLMeasurable (b : ℕ) :
    MeasurableSpace (GeneralLinear b K) := borel _

omit [MeasurableSpace K] in
private theorem determinant_openCellUnipotent (X : X₀) :
    determinant (openCellUnipotent K r t X) = 1 := by
  apply Units.ext
  change (openCellUnipotent K r t X).val.det = 1
  rw [← Matrix.det_submatrix_equiv_self (swapBlockEquiv r t),
    openCellUnipotent_submatrix, Matrix.det_fromBlocks_zero₂₁]
  simp

variable (r t) in
/-- A two-block section with determinant-character covariance admits the
regularized open-cell continuation when the test weight is the inverse relative twist. -/
def TwoBlockDeterminantSectionFor (χ : K →*₀ ℝ≥0)
    (w : (b : ℕ) → ℂ → Sq[b] → ℂ) (N : ℕ → ℂ → ℂ) : Prop :=
  RectangularDeterminantTestFamilyFor χ w N →
  ∀ (μ : Measure A₀) [μ.IsAddHaarMeasure] (ρ : Measure X₀) [ρ.IsAddHaarMeasure] [SFinite ρ],
    let η := weightedRestriction (t + 1) χ μ
    η.IsHaarMeasure → η.IsMulRightInvariant →
    ∀ (g : G) (z : ℂ → ℂ) (α : Kˣ →* ℂˣ) (β : ℂ → Kˣ →* ℂˣ)
      (f : ℂ → G → ℂ), Differentiable ℂ z →
      ContDiffOn ℝ ∞ (fun q : ℂ × S => unitsExtension (fun M => f q.1 ((e).symm M)) q.2)
        (univ ×ˢ {M | IsUnit M}) →
      ContDiffOn ℝ ∞ (unitsExtension (fun M => (α (determinant ((e).symm M)) : ℂ)))
        {M | IsUnit M} →
      (∀ h, Differentiable ℂ (fun u => f u h)) →
      (∀ u (p : (B).parabolic K) (h : G), f u (p.val * h) =
        (α (determinant ((B).leviProjection K p (0 : Fin 2))) : ℂ) *
          (β u (determinant ((B).leviProjection K p (1 : Fin 2))) : ℂ) * f u h) →
      (∀ u, 0 < (z u).re → ∀ A : G₀,
        (↑(χ A.val.det ^ (t + 1 + (r + 1))) : ℂ) *
          (((β u (determinant A) : ℂ) / (α (determinant A) : ℂ)) * w (t + 1) (z u) A.val) = 1) →
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ u, 0 < (z u).re →
        Integrable (fun X => f u (openCellWeyl K r t * openCellUnipotent K r t X * g)) ρ ∧
        H u = N (t + 1) (z u) *
          ∫ X, f u (openCellWeyl K r t * openCellUnipotent K r t X * g) ∂ρ

set_option maxHeartbeats 1300000 in
variable (r t) in
theorem twoBlockDeterminantSection (χ : K →*₀ ℝ≥0)
    (w : (b : ℕ) → ℂ → Sq[b] → ℂ) (N : ℕ → ℂ → ℂ) :
    TwoBlockDeterminantSectionFor r t χ w N := by
  intro hrect μ hμ ρ hρ hρs η hη hηr g z α β f hz hf hα hhol hpar hweight
  let F (q : ℂ × S) := unitsExtension (fun M =>
    removeLeadingDeterminant α (f q.1) ((e).symm M)) q.2
  have hF (u : ℂ) (M : GeneralLinear ((r + 1) + (t + 1)) K) :
      F (u, M.val) = removeLeadingDeterminant α (f u) ((e).symm M) :=
    unitsExtension_val _ _
  have hden (M : S) (hM : IsUnit M) :
      unitsExtension (fun M => (α (determinant ((e).symm M)) : ℂ)) M ≠ 0 := by
    obtain ⟨M, rfl⟩ := hM
    rw [unitsExtension_val]
    exact Units.ne_zero _
  have hα' : ContDiffOn ℝ ∞
      (fun q : ℂ × S => unitsExtension (fun M => (α (determinant ((e).symm M)) : ℂ)) q.2)
      (univ ×ˢ {M | IsUnit M}) :=
    hα.comp contDiff_snd.contDiffOn (fun _ hq => hq.2)
  have hSmooth : ContDiffOn ℝ ∞ F (univ ×ˢ {M | IsUnit M}) := by
    apply (hf.mul (hα'.inv (fun q hq => hden q.2 hq.2))).congr
    rintro ⟨u, M⟩ hq
    obtain ⟨M, rfl⟩ := hq.2
    simp only [hF, Pi.inv_apply, unitsExtension_val,
      removeLeadingDeterminant, div_eq_mul_inv]
  have hEnt (M : S) (hM : IsUnit M) : Differentiable ℂ fun u => F (u, M) := by
    obtain ⟨M, rfl⟩ := hM
    simp_rw [hF, removeLeadingDeterminant]
    exact (hhol ((e).symm M)).div_const _
  have hcov (u : ℂ) (A : G₀) (M M' : S) (hM : IsUnit M) (hM' : IsUnit M')
      (h : trailingBlockRows (a := r + 1) M' = A.val * trailingBlockRows M) :
      F (u, M') = ((β u (determinant A) : ℂ) / (α (determinant A) : ℂ)) * F (u, M) := by
    obtain ⟨M, rfl⟩ := hM
    obtain ⟨M', rfl⟩ := hM'
    have hrows : twoBlockRowProjection ((e).symm M') =
        A.val * twoBlockRowProjection ((e).symm M) := by
      rw [twoBlockRowProjection, twoBlockRowProjection, (e).apply_symm_apply, (e).apply_symm_apply]
      exact h
    rw [hF, hF]
    exact twoBlockRowCovariance (K := K) r t α (β u) (f u) (hpar u) A _ _ hrows
  have hFiber (u : ℂ) (M M' : S) (hM : IsUnit M) (hM' : IsUnit M')
      (h : trailingBlockRows (a := r + 1) M = trailingBlockRows M') :
      F (u, M) = F (u, M') := by
    have he := hcov u 1 M' M hM' hM (by simpa only [Units.val_one, Matrix.one_mul] using h)
    simpa only [map_one, Units.val_one, div_one, one_mul] using he
  have hCancel (u : ℂ) (hu : 0 < (z u).re) (A : G₀) (M M' : S) (hM : IsUnit M)
      (hM' : IsUnit M') (h : trailingBlockRows (a := r + 1) M' = A.val * trailingBlockRows M) :
      (↑(χ A.val.det ^ (t + 1 + (r + 1))) : ℂ) * (F (u, M') * w (t + 1) (z u) A.val) =
        F (u, M) := by
    rw [hcov u A M M' hM hM' h, mul_right_comm _ (F (u, M)), ← mul_assoc, hweight u hu A, one_mul]
  obtain ⟨H, hH, hHv⟩ := twoBlockOpenCellIntegral (K := K) r t χ w N hrect μ ρ hη hηr
    g z F hz hSmooth hEnt hFiber hCancel
  let c : ℂ := α (determinant (openCellWeyl K r t * g))
  have hrec (u : ℂ) (X : X₀) :
      f u (openCellWeyl K r t * openCellUnipotent K r t X * g) =
        c * F (u, twoBlockOpenCellMatrix g X) := by
    rw [twoBlockOpenCellMatrix, hF, (e).symm_apply_apply, removeLeadingDeterminant]
    have hd : determinant (openCellWeyl K r t * openCellUnipotent K r t X * g) =
        determinant (openCellWeyl K r t * g) := by
      simp only [map_mul, determinant_openCellUnipotent, mul_one]
    rw [hd, mul_div_left_comm, show (α (determinant (openCellWeyl K r t * g)) : ℂ) = c from rfl,
      div_self (show c ≠ 0 from Units.ne_zero _), mul_one]
  refine ⟨fun u => c * H u, hH.const_mul c, fun u hu => ?_⟩
  obtain ⟨hi, hv⟩ := hHv u hu
  simp_rw [hrec]
  exact ⟨hi.const_mul c, by rw [integral_const_mul, hv, mul_left_comm]⟩

end Langlands.NormalizedIntertwining.Archimedean
