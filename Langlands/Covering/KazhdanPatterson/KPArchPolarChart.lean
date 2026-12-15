import Langlands.Covering.KazhdanPatterson.KPArchEllipticTransfer
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
open Real Set
namespace Langlands.KazhdanPatterson.KPArchRadial
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "V" => ℝ × ℝ × ℝ × ℝ

/-- Reconstruct from the trace, skew entry, diagonal difference and off-diagonal sum. -/
def polarMatrix (t w x y : ℝ) : M := !![(t+x)/2, (y+w)/2; (y-w)/2, (t-x)/2]

theorem polarMatrix_det (t w x y : ℝ) :
    (polarMatrix t w x y).det = (t ^ 2 + w ^ 2 - x ^ 2 - y ^ 2) / 4 := by
  simp [polarMatrix, Matrix.det_fin_two]
  ring

theorem polarMatrix_entries (g : M) : polarMatrix (g 0 0 + g 1 1) (g 0 1 - g 1 0)
    (g 0 0 - g 1 1) (g 0 1 + g 1 0) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [polarMatrix]

/-- Stereographic parametrization of the trace and skew entry on the determinant-one locus. -/
def polarBase (v x y : ℝ) : M :=
  let L := √(4 + x ^ 2 + y ^ 2)
  polarMatrix (L * (1 - v ^ 2) / (1 + v ^ 2)) (L * (2 * v) / (1 + v ^ 2)) x y

theorem polarBase_det (v x y : ℝ) : (polarBase v x y).det = 1 := by
  have h (L : ℝ) : (L * (1 - v ^ 2) / (1 + v ^ 2)) ^ 2 +
      (L * (2 * v) / (1 + v ^ 2)) ^ 2 = L ^ 2 := by
    field_simp
    ring
  unfold polarBase
  rw [polarMatrix_det, h, Real.sq_sqrt (by positivity)]
  ring

theorem polarBase_inv (t w x y L : ℝ) (h : L ^ 2 = t ^ 2 + w ^ 2)
    (hd : L ^ 2 = 4 + x ^ 2 + y ^ 2) (hp : 0 < L) (ht : 0 < L + t) :
    polarBase (w / (L + t)) x y = polarMatrix t w x y := by
  simp only [polarBase, ← hd, Real.sqrt_sq hp.le]
  congr 1
  · field_simp
    linear_combination (L + t) * h
  · field_simp
    linear_combination w * h

/-- The chart is based at the identity, with the log of the central radius first. -/
def polarChart (z : V) : G :=
  dilate z.1 (Matrix.GeneralLinearGroup.mkOfDetNeZero (polarBase z.2.1 z.2.2.1 z.2.2.2)
    (by rw [polarBase_det]; exact one_ne_zero))

theorem continuous_polarChart : Continuous polarChart := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
  change Continuous (fun z : V => exp z.1 • polarBase z.2.1 z.2.2.1 z.2.2.2)
  refine (Real.continuous_exp.comp continuous_fst).smul (g := fun z : V => polarBase z.2.1 z.2.2.1 z.2.2.2) ?_
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [polarBase, polarMatrix] <;> fun_prop (disch := intro; positivity)

/-- Positive component away from the negative real ray of the trace-skew pair. -/
def polarDomain : Set G := {g | 0 < g.val.det ∧ 0 < lengthParam g + realTrace g}

theorem isOpen_polarDomain : IsOpen polarDomain := by
  exact (isOpen_lt continuous_const (contDiff_det.continuous.comp Units.continuous_val)).inter
    (isOpen_lt continuous_const (continuous_lengthParam.add continuous_realTrace))

/-- Stereographic coordinates on the polar domain. -/
def polarCoord (g : G) : V := (log (radius g), realSkew g / (lengthParam g + realTrace g),
  (project g).val 0 0 - (project g).val 1 1, (project g).val 0 1 + (project g).val 1 0)

theorem continuousOn_polarCoord : ContinuousOn polarCoord polarDomain := by
  have hc : Continuous (fun g : G => (g.val 0 0 - g.val 1 1, g.val 0 1 + g.val 1 0)) := by fun_prop
  exact (continuous_radius.log (fun g => (radius_pos g).ne')).continuousOn.prodMk
    ((continuous_realSkew.continuousOn.div (continuous_lengthParam.add continuous_realTrace).continuousOn
      (fun _ hg => hg.2.ne')).prodMk (hc.comp smooth_project.continuous).continuousOn)

theorem det_project_pos {g : G} (hg : 0 < g.val.det) : (project g).val.det = 1 := by
  have h : 0 < (project g).val.det := by
    rw [project_val, Matrix.det_smul]
    have := radius_pos g
    positivity
  simpa [Real.norm_eq_abs, abs_of_pos h] using norm_det_project g

theorem polarChart_coord {g : G} (hg : g ∈ polarDomain) : polarChart (polarCoord g) = g := by
  have hd := det_project_pos hg.1
  have hs : lengthParam g ^ 2 = realTrace g ^ 2 + realSkew g ^ 2 := by
    rw [lengthParam_polar (by rfl) _ hd, polarLength, Real.sq_sqrt (by positivity)]
  have he : polarMatrix (realTrace g) (realSkew g) ((project g).val 0 0 - (project g).val 1 1)
      ((project g).val 0 1 + (project g).val 1 0) = (project g).val := polarMatrix_entries _
  have hb := congrArg Matrix.det he
  rw [polarMatrix_det, hd] at hb
  refine Eq.trans ?_ (dilate_project g)
  unfold polarChart polarCoord
  apply congrArg (dilate (log (radius g)))
  apply Units.ext
  exact (polarBase_inv _ _ _ _ _ hs (by linarith) (lengthParam_pos g) hg.2).trans he

theorem polarCoord_one : polarCoord 1 = 0 := by
  simp [polarCoord, radius, realSkew]

theorem one_mem_polarDomain : (1 : G) ∈ polarDomain := by
  have ht : realTrace (1 : G) = 2 := by
    change (project (1 : G)).val 0 0 + (project (1 : G)).val 1 1 = 2
    simp [one_add_one_eq_two]
  exact ⟨by simp, add_pos (lengthParam_pos _) (by rw [ht]; norm_num)⟩

theorem polarChart_zero : polarChart 0 = 1 := by
  rw [← polarCoord_one, polarChart_coord one_mem_polarDomain]

theorem exists_polarSection {E : Type*} [Group E] [TopologicalSpace E]
    {p : E →* G} (hp : IsCoveringMap p) :
    ∃ σ : G → E, σ 1 = 1 ∧ ContinuousOn σ polarDomain ∧ ∀ g ∈ polarDomain, p (σ g) = g := by
  obtain ⟨F, ⟨hF, hπ⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨polarChart, continuous_polarChart⟩ 0 1 (by exact (map_one p).trans polarChart_zero.symm)
  refine ⟨F ∘ polarCoord, by rw [Function.comp_apply, polarCoord_one, hF],
    F.continuous.comp_continuousOn continuousOn_polarCoord, fun g hg => ?_⟩
  exact (congrFun hπ (polarCoord g)).trans (polarChart_coord hg)

theorem pos_of_det_project {g : G} (h : (project g).val.det = 1) : 0 < g.val.det := by
  rw [project_val, Matrix.det_smul] at h
  apply pos_of_mul_pos_right (show 0 < (radius g)⁻¹ ^ Fintype.card (Fin 2) * g.val.det by rw [h]; norm_num)
  have := radius_pos g
  positivity

theorem triangle_sq_mem_polarDomain (a b : ℝˣ) (z : ℝ) :
    triangle (a ^ 2) (b ^ 2) z ∈ polarDomain := by
  refine ⟨pos_of_det_project (det_project_triangle_sq (by rfl) a b z), ?_⟩
  rw [realTrace_triangle_sq (by rfl)]
  exact add_pos (lengthParam_pos _) (add_pos_of_nonneg_of_pos (gap_nonneg _) (by norm_num))

theorem OnEllipse.mem_polarDomain {s c : ℝ} {x : ℝ → G} (hx : OnEllipse s c x)
    {w : ℝ} (hw : w ∈ Ioi (√(4 - s ^ 2))) : x w ∈ polarDomain := by
  obtain ⟨hd, _, _, hk⟩ := hx w hw
  refine ⟨pos_of_det_project hd, ?_⟩
  have hw' : 0 < w := (Real.sqrt_nonneg _).trans_lt hw
  have hsq : realTrace (x w) ^ 2 < lengthParam (x w) ^ 2 := by
    rw [lengthParam_polar (by rfl) _ hd, polarLength, hk, Real.sq_sqrt (by positivity)]
    exact lt_add_of_pos_right _ (by positivity)
  have h := lengthParam_pos (x w)
  nlinarith

end Langlands.KazhdanPatterson.KPArchRadial
