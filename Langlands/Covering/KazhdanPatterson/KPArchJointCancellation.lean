import Langlands.Covering.KazhdanPatterson.KPArchFullShear
import Langlands.Covering.KazhdanPatterson.KPArchJointTriangle
import Langlands.Covering.KazhdanPatterson.KPArchPlaceTransfer

/-! # Cancellation on the repeated-eigenvalue triangular lines -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Global.ArchimedeanGL Function _root_.MeasureTheory
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => InfiniteAdelicGL K 2
local notation "M" => GeneralLinear 2 𝕜
local notation "q" => KPArchFactors.q (factors P)

private theorem modelIso_get (u : G) :
    modelIso P (jointCoordinates K u P.place) = getMatrix P u := by
  rw [modelIso_apply]
  cases P <;> apply Matrix.GeneralLinearGroup.ext <;> intro i j <;> rfl

private theorem update_mul (x : ∀ v : I, (L) v) (g h : M) :
    (jointCoordinates K).symm (update x P.place ((modelIso P).symm (g * h))) =
      putMatrix P g * (jointCoordinates K).symm (update x P.place ((modelIso P).symm h)) := by
  apply (jointCoordinates K).injective
  rw [map_mul (jointCoordinates K), ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  funext v
  rw [Pi.mul_apply]
  by_cases hv : v = P.place
  · subst v
    rw [update_self, update_self]
    apply (modelIso P).injective
    rw [map_mul (modelIso P), modelIso_get, get_putMatrix, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  · have hu : putMatrix P g = AdelicGL.infinite K 2 (P.inclusion 2 g) := by
      apply (archimedeanGLCoordinates K 2).injective
      exact ((archimedeanGLCoordinates K 2).apply_symm_apply _).trans
        (P.coordinates_infinite_inclusion g).symm
    have hj : jointCoordinates K (putMatrix P g) v = 1 := by
      rw [hu]; exact P.completionComponent_inclusion_of_ne g hv
    rw [update_of_ne hv, update_of_ne hv, hj, one_mul]

private theorem repeated_triangle {f : (L) P.place → ℂ} (hf : IsSphericalTest P.place f)
    (a : 𝕜ˣ) (z : 𝕜) :
    f ((modelIso P).symm (triangle a a z)) =
      f ((modelIso P).symm (shear z * dilate (Real.log ‖(a : 𝕜)‖) 1)) := by
  have hu : BiUnitaryIn (modelIso P) f := by
    cases P with
    | ofIsReal hv => exact hf.2.2.1 hv
    | ofIsComplex hv => exact hf.2.2.2 hv
  have h (g : M) := eq_profile (f := f ∘ (modelIso P).symm) hu g
  have he (s : ℝ) : shear z * dilate s 1 = dilate s (shear z) := by
    apply Units.ext
    change (shear z).val * (Real.exp s • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) = _
    rw [mul_smul_comm, mul_one]; rfl
  have ha := norm_pos_iff.mpr a.ne_zero
  rw [he]
  refine (h _).trans (Eq.trans ?_ (h _).symm)
  rw [radius_triangle, ← sq, Real.sqrt_sq ha.le, radius_dilate, Real.exp_log ha,
    excess_triangle, div_self ha.ne', Real.log_one, gap_zero, zero_add,
    project_dilate, project_shear, excess_shear]
  simp [radius]

private local instance ms : MeasurableSpace 𝕜 := borel _
private local instance bs : BorelSpace 𝕜 := ⟨rfl⟩
variable (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

omit [ν.IsAddHaarMeasure] in
theorem HasZeroShearIntegral.triangle {f : G → ℂ} (h : HasZeroShearIntegral P ν f)
    (hf : IsJointSphericalTest (f ∘ (jointCoordinates K).symm)) (x : ∀ v : I, (L) v) (a : 𝕜ˣ) :
    (∫ z, f ((jointCoordinates K).symm (update x P.place ((modelIso P).symm (triangle a a z)))) ∂ν)
      = 0 := by
  let u := (jointCoordinates K).symm
    (update x P.place ((modelIso P).symm (dilate (Real.log ‖(a : 𝕜)‖) 1)))
  have hq : q u = u := by
    change (putMatrix P (project (getMatrix P u)))⁻¹ * u = u
    rw [← modelIso_get, show u = (jointCoordinates K).symm _ from rfl,
      ContinuousMulEquiv.apply_symm_apply, update_self, ContinuousMulEquiv.apply_symm_apply,
      project_dilate, map_one, map_one, inv_one, one_mul]
  refine Eq.trans ?_ (h u)
  apply integral_congr_ae
  filter_upwards with z
  refine (repeated_triangle P (hf.2.2 P.place x) a z).trans ?_
  rw [comp_apply, update_mul, hq]
  rfl

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

/-- The fully averaged signed test expressed on the product of completion groups. -/
def signedJointSource (s : KPSplitPair K) (x : ∀ v : I, (L) v) : ℂ :=
  (fullAverage (signedKernel P μ s)).val.val ((jointCoordinates K).symm x)

theorem signedJointSource_spherical (s : KPSplitPair K) :
    IsJointSphericalTest (signedJointSource P μ s) := fullAverage_spherical _

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension

/-- Vanishing on the lifted repeated-eigenvalue lines for arbitrary complementary data. -/
theorem jointTransfer_signed_cancel (D : TriangleMatching P C he)
    (T : ∀ v : I, MatchingOperator v C he) (hT : T P.place = D.op) (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    (x : ∀ v : I, (E) v) (a : 𝕜ˣ) :
    let U := fun z => jointTransfer T (signedJointSource P μ s) (D.path x a a z)
    Integrable U ν ∧ (∫ z, U z ∂ν) = 0 := by
  have hf := signedJointSource_spherical P μ s
  obtain ⟨hi, _, heq⟩ := D.jointTransfer_triangle ν T hT hf x a a
  exact ⟨hi, heq.trans (mul_eq_zero_of_right _
    ((fullAverage_signed_shear P ν μ s h).triangle P ν hf _ a))⟩

end Langlands.KazhdanPatterson.KPArchRadial
