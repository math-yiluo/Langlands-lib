import Langlands.Covering.KazhdanPatterson.KPArchHalfTransfer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
open Real MeasureTheory Set
namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

/-- A family on one ray of fixed real trace and logarithmic scale, allowing either orientation. -/
def OnEllipse (s c : ℝ) (x : ℝ → G) : Prop :=
  ∀ w ∈ Ioi (√(4 - s ^ 2)), (project (x w)).val.det = 1 ∧
    log (radius (x w)) = c ∧ realTrace (x w) = s ∧ realSkew (x w) ^ 2 = w ^ 2

theorem OnEllipse.excess_eq {s c : ℝ} {x : ℝ → G} (hx : OnEllipse s c x)
    (hI : RCLike.I = (0 : 𝕜)) {w : ℝ} (hw : w ∈ Ioi (√(4 - s ^ 2))) :
    excess (project (x w)) = w ^ 2 + s ^ 2 - 4 := by
  obtain ⟨hd, _, ht, hk⟩ := hx w hw
  have h := lengthParam_sq (x w)
  rw [lengthParam_polar hI _ hd, polarLength, Real.sq_sqrt (by positivity), ht, hk] at h
  linarith

theorem integral_elliptic_halfTransfer (hI : RCLike.I = (0 : 𝕜))
    {f : G → ℂ} (hf : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g)
    {s c : ℝ} (hs : s ^ 2 ≤ 4) {x y : ℝ → G} (hx : OnEllipse s c x)
    (hy : OnEllipse (s ^ 2 - 2) (2 * c) y) :
    (∫ w in Ioi (√(4 - (s ^ 2 - 2) ^ 2)), halfTransfer f (y w)) =
      ∫ u in Ioi (√(4 - s ^ 2)), f (x u) := by
  refine Eq.trans ?_ ((halfProfile_elliptic s hs (profile f c)).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    obtain ⟨hd, hc, ht, hk⟩ := hy w hw
    dsimp only
    rw [halfTransfer_polar hI f _ hd, hc, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0), ht]
    simp only [halfProfile, halfWeight, polarLength, hk]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [eq_profile hf (x u), (hx u hu).2.1, hx.excess_eq hI hu]

/-- Matrix with equal diagonal entries, trace `s`, and skew entry `w`. -/
def ellipseMatrix (s w : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![↑(s / 2), ↑((√(w ^ 2 + s ^ 2 - 4) + w) / 2);
    ↑((√(w ^ 2 + s ^ 2 - 4) - w) / 2), ↑(s / 2)]

theorem ellipseMatrix_det (s w : ℝ) (hw : 0 ≤ w ^ 2 + s ^ 2 - 4) :
    (ellipseMatrix (𝕜 := 𝕜) s w).det = 1 := by
  have h : s / 2 * (s / 2) - (√(w ^ 2 + s ^ 2 - 4) + w) / 2 *
      ((√(w ^ 2 + s ^ 2 - 4) - w) / 2) = 1 := by
    nlinarith [Real.sq_sqrt hw]
  simp only [ellipseMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub, h, RCLike.ofReal_one]

/-- Elliptic representative, extended by the identity when the skew entry is inadmissible. -/
def ellipse (s c w : ℝ) : G :=
  if hw : 0 ≤ w ^ 2 + s ^ 2 - 4 then
    dilate c (Matrix.GeneralLinearGroup.mkOfDetNeZero (ellipseMatrix s w)
      (by rw [ellipseMatrix_det s w hw]; exact one_ne_zero))
  else 1

theorem onEllipse_ellipse (s c : ℝ) : OnEllipse s c (ellipse (𝕜 := 𝕜) s c) := by
  intro w hw
  have h : 0 ≤ w ^ 2 + s ^ 2 - 4 := by
    have hsq : (√(4 - s ^ 2)) ^ 2 ≤ w ^ 2 := by gcongr; exact le_of_lt hw
    by_cases ht : 0 ≤ 4 - s ^ 2
    · linarith [Real.sq_sqrt ht]
    · linarith [sq_nonneg w]
  let g : G := Matrix.GeneralLinearGroup.mkOfDetNeZero (ellipseMatrix s w)
    (by rw [ellipseMatrix_det s w h]; exact one_ne_zero)
  have hg : g.val = ellipseMatrix s w := rfl
  have hd : g.val.det = 1 := hg ▸ ellipseMatrix_det s w h
  have hp := project_eq_self (show ‖g.val.det‖ = 1 by rw [hd, norm_one])
  have he : ellipse s c w = dilate c g := by rw [ellipse, dite_eq_left h]
  rw [he, realTrace, realSkew, project_dilate, hp, radius_dilate, radius, hd, norm_one,
    Real.sqrt_one, mul_one, log_exp, hg]
  simp only [ellipseMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_sub, RCLike.ofReal_re, true_and]
  constructor <;> ring

theorem continuousOn_ellipse (s c : ℝ) :
    ContinuousOn (ellipse (𝕜 := 𝕜) s c) (Ici (√(4 - s ^ 2))) := by
  have hm : Continuous (ellipseMatrix (𝕜 := 𝕜) s) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ellipseMatrix] <;> fun_prop
  apply Units.isOpenEmbedding_val.isEmbedding.continuousOn_iff.2
  apply ((continuous_const (y := exp c)).smul hm).continuousOn.congr
  intro w hw
  have h : 0 ≤ w ^ 2 + s ^ 2 - 4 := by
    have hsq : (√(4 - s ^ 2)) ^ 2 ≤ w ^ 2 := by gcongr; exact hw
    rw [Real.sq_sqrt'] at hsq
    linarith [le_max_left (4 - s ^ 2) 0]
  rw [Function.comp_apply, ellipse, dite_eq_left h]
  rfl

theorem continuous_realSkew : Continuous (realSkew (𝕜 := 𝕜)) := by
  have hc : Continuous (fun g : G => RCLike.re (g.val 0 1 - g.val 1 0)) := by fun_prop
  exact hc.comp smooth_project.continuous

theorem integrableOn_ellipse {f : G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (s c : ℝ) :
    IntegrableOn (fun w => f (ellipse s c w)) (Ioi (√(4 - s ^ 2))) := by
  have hk := (hc.isCompact.image continuous_realSkew.abs).inter_right
    (isClosed_Ici (a := √(4 - s ^ 2)))
  apply IntegrableOn.of_inter_support measurableSet_Ioi
  apply (ContinuousOn.integrableOn_compact hk
    ((hf.comp_continuousOn (continuousOn_ellipse s c)).mono inter_subset_right)).mono_set
  intro w hw
  have he := (onEllipse_ellipse (𝕜 := 𝕜) s c w hw.1).2.2.2
  have hw' : 0 ≤ w := (Real.sqrt_nonneg _).trans (le_of_lt hw.1)
  refine ⟨⟨ellipse s c w, subset_tsupport _ hw.2, ?_⟩, Ioi_subset_Ici_self hw.1⟩
  change |realSkew (ellipse (𝕜 := 𝕜) s c w)| = w
  rw [← Real.sqrt_sq_eq_abs, he, Real.sqrt_sq hw']

end Langlands.KazhdanPatterson.KPArchRadial
