import Langlands.Covering.KazhdanPatterson.KPArchEllipticFrame
import Langlands.Covering.KazhdanPatterson.KPArchSplitQuotient

/-! # Triangular representatives of elliptic centralizer cosets -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Matrix.Norms.Operator Real
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange TraceFormula QuotientIntegration _root_.MeasureTheory
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "A" => ellipticFrames

/-- Triangular representative with determinant of absolute value one. -/
def frameMatrix (z : A) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![z.val.1,z.val.2; 0, |z.val.1|⁻¹]
    (by have hz : z.val.1 ≠ 0 := z.property; simp [Matrix.det_fin_two, hz])

theorem frameMatrix_val (z : A) : (frameMatrix z).val = !![z.val.1,z.val.2; 0, |z.val.1|⁻¹] := rfl

theorem frameMatrix_inv (z : A) : ((frameMatrix z)⁻¹).val =
    !![z.val.1⁻¹, -z.val.1⁻¹ * z.val.2 * |z.val.1|; 0, |z.val.1|] := by
  have hz : z.val.1 ≠ 0 := z.property
  apply left_inv_eq_right_inv (Units.inv_val (frameMatrix z))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameMatrix_val, Matrix.mul_apply, Fin.sum_univ_two, hz]
  field_simp
  ring

theorem frameMatrix_product (g z : A) : frameMatrix (frameProduct g z) = frameMatrix z * frameMatrix g := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameMatrix_val, frameProduct, frameRight, Matrix.mul_apply, Fin.sum_univ_two, abs_mul, mul_comm]

theorem continuous_frameMatrix : Continuous frameMatrix := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
  apply continuous_matrix
  intro i j
  have hn (z : A) : |z.val.1| ≠ 0 := abs_ne_zero.mpr z.property
  fin_cases i <;> fin_cases j <;> simp [frameMatrix_val] <;> fun_prop (disch := exact hn)

/-- A real matrix acts as a complex scalar for the standard complex structure. -/
def IsComplexScalar (g : G) : Prop :=
  g.val 0 0 = g.val 1 1 ∧ g.val 0 1 = -g.val 1 0

theorem complexScalar_comm_iff {x : G} (hx : IsComplexScalar x) (hn : x.val 0 1 ≠ 0) (g : G) :
    x * g = g * x ↔ IsComplexScalar g := by
  obtain ⟨ha,hb⟩ := hx
  have hc : x.val 1 0 = -x.val 0 1 := by linarith
  constructor
  · intro h
    have h₀ := congrArg (fun y : G => y.val 0 0) h
    have h₁ := congrArg (fun y : G => y.val 0 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hc] at h₀ h₁
    constructor <;> apply mul_left_cancel₀ hn <;> linarith
  · rintro ⟨hd,he⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hc, hd, he] <;> ring

private theorem scalar_frame_iff (g : G) (z : A) :
    IsComplexScalar (g * (frameMatrix z)⁻¹) ↔
      g.val 0 0 = - g.val 1 0 * (z.val.2 * |z.val.1|) + g.val 1 1 * (z.val.1 * |z.val.1|) ∧
      g.val 1 0 = g.val 0 0 * (z.val.2 * |z.val.1|) - g.val 0 1 * (z.val.1 * |z.val.1|) := by
  have hz : z.val.1 ≠ 0 := z.property
  simp only [IsComplexScalar, Units.val_mul, frameMatrix_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> field_simp at * <;> linarith

private theorem exists_signed_sqrt (r : ℝ) (hr : r ≠ 0) : ∃ u : ℝ, u ≠ 0 ∧ u * |u| = r := by
  rcases lt_or_gt_of_ne hr with h | h
  · have hp := Real.sqrt_pos.mpr (neg_pos.mpr h)
    exact ⟨-√(-r), (neg_neg_of_pos hp).ne, by rw [abs_neg, abs_of_pos hp, neg_mul, ← sq,
      Real.sq_sqrt (neg_nonneg.mpr h.le), neg_neg]⟩
  · have hp := Real.sqrt_pos.mpr h
    exact ⟨√r, hp.ne', by rw [abs_of_pos hp, ← sq, Real.sq_sqrt h.le]⟩

theorem exists_scalar_frame (g : G) : ∃ z : A, IsComplexScalar (g * (frameMatrix z)⁻¹) := by
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  have hn : g.val 0 0 ^ 2 + g.val 1 0 ^ 2 ≠ 0 := by
    intro h
    have ha : g.val 0 0 = 0 := by nlinarith [sq_nonneg (g.val 1 0)]
    have hc : g.val 1 0 = 0 := by nlinarith [sq_nonneg (g.val 0 0)]
    exact hd (by simp [Matrix.det_fin_two, ha, hc])
  obtain ⟨u,hu,he⟩ := exists_signed_sqrt _ (div_ne_zero hn hd)
  let t := (g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1) / g.val.det / |u|
  refine ⟨⟨(u,t),hu⟩,(scalar_frame_iff _ _).2 ?_⟩
  dsimp only [t]
  rw [he, div_mul_cancel₀ _ (abs_ne_zero.mpr hu)]
  constructor <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem unique_scalar_frame (z y : A) (h : IsComplexScalar (frameMatrix y * (frameMatrix z)⁻¹)) :
    z = y := by
  rw [scalar_frame_iff] at h
  have hy : y.val.1 ≠ 0 := y.property
  simp [frameMatrix_val] at h
  have h₁ : y.val.1 * |y.val.1| = z.val.1 * |z.val.1| := by
    calc
      _ = (|y.val.1|⁻¹ * (z.val.1 * |z.val.1|)) * |y.val.1| := congrArg (· * |y.val.1|) h.1
      _ = _ := by field_simp
  have he : y.val.1 = z.val.1 := by
    have ha := congrArg abs h₁
    simp only [abs_mul, abs_abs] at ha
    have hab : |y.val.1| = |z.val.1| := by nlinarith [abs_nonneg y.val.1, abs_nonneg z.val.1]
    rw [← hab] at h₁
    exact mul_right_cancel₀ (abs_ne_zero.mpr hy) h₁
  apply Subtype.ext
  refine Prod.ext he.symm ?_
  apply mul_right_cancel₀ (abs_ne_zero.mpr hy)
  apply mul_left_cancel₀ hy
  have hk := h.2
  rw [← he] at hk
  linarith

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (e : E ≃ₜ* G) (x : E) (p : G)
local notation "H" => twistedCentralizer (MonoidHom.id E) x
local notation "y₀" => p⁻¹ * e x * p

/-- Frame coordinates transported to cosets of the original centralizer. -/
def ellipticCoset (z : A) : LeftQuotient H :=
  leftQuotientMap H (e.symm (p * frameMatrix z))

omit [IsTopologicalGroup E] in
private theorem ellipticCoset_eq (hx : IsComplexScalar (y₀)) (hn : (y₀).val 0 1 ≠ 0)
    (z : A) (g : E) : ellipticCoset e x p z = leftQuotientMap H g ↔
      IsComplexScalar (p⁻¹ * e g * (frameMatrix z)⁻¹) := by
  rw [ellipticCoset, leftQuotientMap_apply, leftQuotientMap_apply, Quotient.eq,
    QuotientGroup.rightRel_apply, twistedCentralizer_id,
    Subgroup.mem_centralizer_singleton_iff, ← e.injective.eq_iff, ← complexScalar_comm_iff hx hn]
  simp only [map_mul, map_inv, e.apply_symm_apply, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left, mul_right_inj]
  simp only [← mul_assoc]
  rw [eq_comm, mul_inv_eq_iff_eq_mul]

theorem bijective_ellipticCoset (hx : IsComplexScalar (y₀)) (hn : (y₀).val 0 1 ≠ 0) :
    Function.Bijective (ellipticCoset e x p) := by
  constructor
  · intro z y h
    have ha := (ellipticCoset_eq e x p hx hn z (e.symm (p * frameMatrix y))).mp h
    rw [e.apply_symm_apply, inv_mul_cancel_left] at ha
    exact unique_scalar_frame z y ha
  · intro q
    obtain ⟨g,rfl⟩ := (leftQuotient_isOpenQuotientMap H).surjective q
    obtain ⟨z,hz⟩ := exists_scalar_frame (p⁻¹ * e g)
    exact ⟨z, (ellipticCoset_eq e x p hx hn z g).mpr hz⟩

theorem integral_ellipticQuotient (hx : IsComplexScalar (y₀)) (hn : (y₀).val 0 1 ≠ 0)
    (ν : Measure (LeftQuotient H)) [ν.Regular] (hi : ∀ g, MeasurePreserving (rightTranslate H g) ν ν) :
    ∃ c : ℝ, ∀ (f : LeftQuotient H → ℂ) (_ : Continuous f) (φ : ℝ → ℂ) (b : ℝ), 0 < b →
      Measurable φ → (∀ z : A, 1 < ellipticHeight z.val →
        f (ellipticCoset e x p z) = φ (b * ellipticHeight z.val)) →
      b • (∫ q, f q ∂ν) = c • ∫ u in Set.Ioi b, φ u := by
  have : T2Space E := e.toHomeomorph.symm.t2Space
  have hc : IsClosed (H : Set E) := by
    change IsClosed {g : E | g⁻¹ * x * g = x}
    exact isClosed_eq (by fun_prop) continuous_const
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hc
  have : SecondCountableTopology G := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : SecondCountableTopology E := e.toHomeomorph.secondCountableTopology
  have : SecondCountableTopology (LeftQuotient H) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have hj : Continuous (ellipticCoset e x p) := (leftQuotient_isOpenQuotientMap H).continuous.comp
    (e.symm.continuous.comp (continuous_const.mul continuous_frameMatrix))
  refine integral_frame_height ν _ hj (bijective_ellipticCoset e x p hx hn) ?_
  intro g
  refine ⟨_,hi (e.symm (frameMatrix g)),fun z => ?_⟩
  change leftQuotientMap H (e.symm (p * frameMatrix (frameProduct g z))) =
    leftQuotientMap H (e.symm (p * frameMatrix z) * e.symm (frameMatrix g))
  rw [frameMatrix_product, ← mul_assoc, map_mul]

end Langlands.KazhdanPatterson.KPArchRadial
