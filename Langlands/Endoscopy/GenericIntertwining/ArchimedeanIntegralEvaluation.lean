import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMomentEvaluation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylSmooth

/-! # Regular evaluations of shifted Weyl integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Analysis.Meromorphic MeasureTheory Set
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

local notation "I" => P.normalizedInductionSmooth σ

theorem continuous_section_eval (hσ : σ.IsUnitary) (ν : P.ComplexDual) (g : G) :
    Continuous[P.smoothInductionTopology σ ν, inferInstance] (fun F : I ν => F.val g) := by
  let : TopologicalSpace ↥(I ν) := P.smoothInductionTopology σ ν
  have he := (P.continuous_normalizedInductionCompactRestriction σ ν).eval
    (continuous_const (y := (1 : R.maximalCompact)))
  refine (he.comp ((P.continuous_smoothInductionTranslation σ ν hσ).comp
    (continuous_const (y := g⁻¹) |>.prodMk continuous_id))).congr fun F => ?_
  change F.val ((g⁻¹)⁻¹ * 1) = F.val g
  rw [inv_inv, mul_one]

namespace WeylLift

variable (w : WeylLift P Q)

/-- The value at the identity of an intertwiner. -/
def origin (A : w.Operator σ ν) : I ν →ₗ[ℂ] σ.Space where
  toFun F := (A F).val 1
  map_add' F H := by rw [map_add]; rfl
  map_smul' c F := by rw [map_smul]; rfl

theorem origin_translate (A : w.Operator σ ν) (F : I ν) (g : G) :
    w.origin A (Ind P σ ν g⁻¹ F) = (A F).val g := by
  change (A (Ind P σ ν g⁻¹ F)).val 1 = _
  rw [A.isIntertwining _ _ g⁻¹]
  change (A F).val ((g⁻¹)⁻¹ * 1) = _
  rw [inv_inv, mul_one]

theorem continuous_origin (hσ : σ.IsUnitary) {A : w.Operator σ ν} (hA : w.SmoothContinuous A) :
    Continuous[P.smoothInductionTopology σ ν, inferInstance] (w.origin A) := by
  let : TopologicalSpace ↥(I ν) := P.smoothInductionTopology σ ν
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) (w.parameter ν)) :=
    Q.smoothInductionTopology (w.act σ) (w.parameter ν)
  exact (continuous_section_eval (σ := w.act σ) (fun g => hσ (w.levi g))
    (w.parameter ν) 1).comp hA

variable [MeasurableSpace w.domain] {μ : Measure w.domain} [BorelSpace w.domain]
  (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)

/-- The integral on the open convergence region, extended by zero elsewhere. -/
def integralFamily (ν : P.ComplexDual) : w.Operator σ ν := by
  classical
  exact if h : ν ∈ w.shiftedRegion μ 0 then
    w.integralOperator hσ (interior_subset (s := {t | Integrable (w.weight t) μ})
      (w.shiftedRegion_zero μ ▸ h)) hμ else 0

theorem realizes_integralFamily (hν : ν ∈ w.shiftedRegion μ 0) :
    w.Realizes μ (w.integralFamily hσ hμ ν) := by
  rw [integralFamily, dite_eq_left hν]
  exact w.realizes_integralOperator hσ _ hμ

theorem continuous_integralFamily (ν : P.ComplexDual) :
    w.SmoothContinuous (w.integralFamily hσ hμ ν) := by
  by_cases h : ν ∈ w.shiftedRegion μ 0
  · exact w.continuous_of_realizes hσ
      (interior_subset (s := {t | Integrable (w.weight t) μ}) (w.shiftedRegion_zero μ ▸ h))
      (w.realizes_integralFamily hσ hμ h)
  rw [integralFamily, dite_eq_right h]
  exact @continuous_const _ _ (P.smoothInductionTopology σ ν)
    (Q.smoothInductionTopology (w.act σ) (w.parameter ν)) 0

theorem regular_integralFamily :
    RegularEvaluation hσ id (w.shiftedRegion μ 0)
      (fun ν => w.origin (w.integralFamily hσ hμ ν)) := by
  let J := w.integralFamily hσ hμ
  have hc (ν) := w.continuous_origin hσ (w.continuous_integralFamily hσ hμ ν)
  have hw : ∀ ν ∈ w.shiftedRegion μ 0, Integrable (w.weight ν) μ := by
    rw [w.shiftedRegion_zero]
    exact fun _ h => interior_subset (s := {t | Integrable (w.weight t) μ}) h
  have hJ : ∀ ν ∈ w.shiftedRegion μ 0, w.Realizes μ (J ν) :=
    fun _ h => w.realizes_integralFamily hσ hμ h
  refine ⟨hc, ?_, ?_⟩
  · intro x F g D
    let L : Q.normalizedInductionSmooth (w.act σ) 0 →ₗ[ℂ] ℂ :=
      { toFun := fun H => D (H.val g)
        map_add' := fun H H' => map_add D (H.val g) (H'.val g)
        map_smul' := fun c H => map_smul D c (H.val g) }
    have hL : Continuous[Q.smoothInductionTopology (w.act σ) 0, inferInstance] L := by
      let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) 0) :=
        Q.smoothInductionTopology (w.act σ) 0
      exact D.continuous.comp (continuous_section_eval (σ := w.act σ) (fun k => hσ (w.levi k)) 0 g)
    have ha := w.differentiableOn_smoothTest_of_realizes hσ (w.isOpen_shiftedRegion μ 0)
      hw hJ (.flat F) hL
    let ev := Q.complexDualEvalCLM (Q.iwasawaHeight g)
    have hb := ((ev.differentiable.comp w.parameterEquiv.differentiable).neg.cexp)
    refine (hb.differentiableOn.mul ha).congr fun ν _ => ?_
    dsimp only [id]
    rw [origin_translate]
    change D ((J ν (flatTransport σ x ν F)).val g) =
      Complex.exp (-(w.parameter ν (Q.iwasawaHeight g))) *
        D ((flatTransport (w.act σ) (w.parameter ν) 0 (J ν (flatTransport σ x ν F))).val g)
    rw [flatTransport_apply, sub_zero, map_smul, smul_eq_mul, ← mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  intro x F D
  refine (w.analyticOnNhd_compactRestriction hσ (w.isOpen_shiftedRegion μ 0)
    hw hJ F 0 D).differentiableOn.congr fun ν _ => ?_
  apply congrArg D
  apply ContinuousMap.ext
  intro k
  change w.origin (J ν) (Ind P σ ν (k : G)⁻¹ (flatTransport σ x ν F)) =
    (inPicture x 0 (J ν) F).val k
  rw [origin_translate, inPicture_apply, flatTransport_compact]

theorem regular_shiftedIntegral (j : ℕ) :
    RegularEvaluation hσ (· + P.determinantShift j) (w.shiftedRegion μ j)
      (fun ν => w.origin (w.integralFamily hσ hμ (ν + P.determinantShift j))) := by
  have hm : MapsTo (· + P.determinantShift j) (w.shiftedRegion μ j) (w.shiftedRegion μ 0) := by
    rw [w.shiftedRegion_zero]
    exact fun _ h => h
  have hd := (differentiable_id (𝕜 := ℂ) (E := P.ComplexDual)).add_const (P.determinantShift j)
  have h := w.regular_integralFamily hσ hμ
  exact ⟨fun ν => h.cont _, fun F g D => (h.point F g D).comp hd.differentiableOn hm,
    fun F D => (h.compact F D).comp hd.differentiableOn hm⟩

variable {j : ℕ}

/-- The moment of a coefficient in the determinant translation space. -/
def integralMoment (e : P.nilradicalCoeffSpace j) (ν : P.ComplexDual) :
    I (ν + P.determinantShift j) →ₗ[ℂ] σ.Space :=
  (w.origin (w.integralFamily hσ hμ ν)).comp (momentMul σ ν e)

theorem extendible_integralMoment_of_constant [IsFiniteMeasureOnCompacts μ]
    (hw : w.HasOppositeRepresentatives) {e : P.nilradicalCoeffSpace j}
    (he : ∀ n : radical Q, e.val ((n : G)⁻¹ * w.rep) = e.val w.rep) :
    w.integralMoment hσ hμ e ∈ extendibleEvaluations (· + P.determinantShift j)
      (w.shiftedRegion μ 0) (w.shiftedRegion μ j) σ.Space hσ := by
  refine ⟨_, (w.regular_shiftedIntegral hσ hμ j).smul (differentiable_const (e.val w.rep)), ?_⟩
  intro ν hν
  have hν' : ν + P.determinantShift j ∈ w.shiftedRegion μ 0 := by
    rw [w.shiftedRegion_zero]
    exact w.monotone_shiftedRegion hμ hw (Nat.zero_le j) hν
  apply LinearMap.ext
  intro F
  have hk : w.kernel (momentMul σ ν e F) 1 = e.val w.rep • w.kernel F 1 := by
    funext z
    induction z using Quotient.inductionOn with
    | h n => rw [Pi.smul_apply, kernel_mk, kernel_mk, momentMul_apply, one_mul, he]
  change (w.integralFamily hσ hμ ν (momentMul σ ν e F)).val 1 =
    e.val w.rep • (w.integralFamily hσ hμ (ν + P.determinantShift j) F).val 1
  rw [← (w.realizes_integralFamily hσ hμ hν _ _).2, hk,
    ← (w.realizes_integralFamily hσ hμ hν' F 1).2]
  exact integral_smul _ _

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
