import Langlands.Representation.RealReductive.UnitaryLieCutoffCartanConstancy
import Langlands.Representation.RealReductive.UnitaryLieCartanCommutator
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local constancy in the ambient cutoff parameter
-/

open Filter Function Langlands.Analysis Langlands.LinearLieGroup Langlands.Shimura
open MeasureTheory MeasureTheory.Measure NormedSpace Set
open scoped Classical Distributions Matrix.Norms.Operator RightActions Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Dual" => A →L[ℝ] ℝ
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

open private exists_cutoffTest from
  Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform
open private traceDirection traceWeight traceDirection_skew from
  Langlands.Representation.RealReductive.UnitaryLieTraceContraction

/-- Real covectors that vanish on the positive semidefinite cone. -/
def unitaryLiePositiveConeAnnihilator (p : ι → ℕ) : Submodule ℝ Dual where
  carrier := {q | ∀ X ∈ unitaryLiePositiveCone p, q X = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hq hr X hX => by simp [hq X hX, hr X hX]
  smul_mem' := fun s _ hq X hX => by simp [hq X hX]

/-- The cutoff function depends only on the restriction of the covector
    to the positive semidefinite cone. -/
theorem unitaryLieChamberCutoffTransform_eq_of_eqOn
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) {ℓ q : Dual} (hℓ : ℓ ∈ unitaryLiePositiveDualCone p)
    (hq : q ∈ unitaryLiePositiveDualCone p) (he : EqOn ℓ q (unitaryLiePositiveCone p)) :
    unitaryLieChamberCutoffTransform μ w cutoff ℓ =
      unitaryLieChamberCutoffTransform μ w cutoff q := by
  obtain ⟨F, hF⟩ := exists_cutoffTest cutoff ℓ hℓ
  have hFq : EqOn F (fun X => cutoff (q X)) (unitaryLiePositiveCone p) :=
    hF.trans fun X hX => congrArg cutoff (he hX)
  rw [unitaryLieChamberCutoffTransform_eq μ w hw hθ cutoff ℓ hℓ F hF,
    unitaryLieChamberCutoffTransform_eq μ w hw hθ cutoff q hq F hFq]

private theorem unitaryLieTraceGradient_mem_unitaryLie (q : Dual) :
    unitaryLieTraceGradient p q ∈ unitaryLie ι n p := by
  unfold unitaryLieTraceGradient SmoothComplexGerm.quadraticGradient
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    ((mem_unitaryLie_iff _).mpr (traceDirection_skew j))

local notation "SkewSpace" => unitaryLie ι n p
local notation "ConeAnnihilator" => unitaryLiePositiveConeAnnihilator (n := n) p
local notation "Coordinates" M => Fin (Module.finrank ℝ M) → ℝ
local notation "ChartDomain" =>
  Angles × ((Coordinates ↥SkewSpace) × (Coordinates ↥ConeAnnihilator))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the source chamber contains a positive angle, the chamber cutoff transform
    is locally constant on an ambient dual neighborhood of the negative trace
    covector of any regular positive diagonal parameter. -/
theorem eventuallyEq_unitaryLieChamberCutoffTransform_negativeTrace
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) {η : Angles} (hη : η ∈ unitaryLieRegularPositiveTraceAngles p) :
    let ℓ := unitaryLieNegativeTraceCovector (torusAngleMap ι n η)
    unitaryLieChamberCutoffTransform μ w cutoff =ᶠ[𝓝 ℓ]
      fun _ => unitaryLieChamberCutoffTransform μ w cutoff ℓ := by
  have : FiniteDimensional ℝ Dual :=
    ContinuousLinearMap.finiteDimensional (𝕜 := ℝ) (E := A) (F := ℝ)
  have : Module.Free ℝ ConeAnnihilator := Module.Free.of_divisionRing ℝ ConeAnnihilator
  let s : SkewSpace ≃L[ℝ] Coordinates ↥SkewSpace := (Module.finBasis ℝ SkewSpace).equivFunL
  let k : ConeAnnihilator ≃L[ℝ] Coordinates ↥ConeAnnihilator :=
    Module.Basis.equivFunL (𝕜 := ℝ) (E := ↥ConeAnnihilator) (Module.finBasis ℝ ConeAnnihilator)
  let d : Dual ≃L[ℝ] Coordinates Dual :=
    Module.Basis.equivFunL (𝕜 := ℝ) (E := Dual) (Module.finBasis ℝ Dual)
  let D := torusAngleMap ι n η
  let N := unitaryLieNegativeTraceCovector (ι := ι) (n := n)
  let a : ChartDomain →L[ℝ] Angles := ContinuousLinearMap.fst ℝ _ _
  let v : ChartDomain →L[ℝ] SkewSpace :=
    s.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let u : ChartDomain →L[ℝ] ConeAnnihilator :=
    k.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let b : ChartDomain →L[ℝ] A := (SkewSpace).subtypeL.comp v
  let r : ChartDomain →L[ℝ] Dual := (ConeAnnihilator).subtypeL.comp u
  let δ : ChartDomain →L[ℝ] A := (torusAngleMap ι n).toContinuousLinearMap.comp a
  let Y (z : ChartDomain) : A := exp (-(b z)) * torusAngleMap ι n (η + a z) * exp (b z)
  let Φ (z : ChartDomain) : Dual := N (Y z) + r z
  have hΦ₀ : Φ 0 = N D := by simp [Φ, Y, D]
  have hd : HasStrictFDerivAt (fun z : ChartDomain => torusAngleMap ι n (η + a z)) δ 0 := by
    simpa [map_add, δ, D] using δ.hasStrictFDerivAt.const_add D
  have hExp {L : ChartDomain →L[ℝ] A} : HasStrictFDerivAt (fun z => exp (L z)) L 0 := by
    have h : HasStrictFDerivAt exp (1 : A →L[ℝ] A) (L 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact (h.comp (0 : ChartDomain) L.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  let B : ChartDomain →L[ℝ] A := D • b + δ + (-b) <• D
  have hY : HasStrictFDerivAt Y B 0 := by
    apply ((hExp (L := -b)).fun_mul' hd |>.fun_mul' (hExp (L := b))).congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    simp only [map_zero, exp_zero, add_zero, one_mul, one_smul,
      MulOpposite.op_one, B, D, add_assoc]
  let dN := d.toContinuousLinearMap.comp N
  let dr := d.toContinuousLinearMap.comp r
  let L : ChartDomain →L[ℝ] Coordinates Dual := dN.comp B + dr
  have hΦ : HasStrictFDerivAt (fun z => d (Φ z)) L 0 := by
    change HasStrictFDerivAt (fun z => d (N (Y z) + r z)) L 0
    simp only [map_add]
    exact (dN.hasStrictFDerivAt.comp (0 : ChartDomain) hY).add dr.hasStrictFDerivAt
  have hsurj : L.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    let q := d.symm y
    let X := unitaryLieTraceGradient p q
    have hX := (mem_unitaryLie_iff X).mp (unitaryLieTraceGradient_mem_unitaryLie (p := p) q)
    let V : SkewSpace := ⟨unitaryCartanCommutatorPreimage η X,
      (mem_unitaryLie_iff _).mpr (unitaryCartanCommutatorPreimage_skew η hX)⟩
    let R : ConeAnnihilator := ⟨q - N X, fun Z hZ => by
      simp [N, X, unitaryLieNegativeTraceCovector_traceGradient q
        (productUnitaryInvolution_eq_neg_of_mem_positiveCone hZ)]⟩
    let z : ChartDomain := (unitaryCartanAngles X, s V, k R)
    refine ⟨z, ?_⟩
    have hB : B z = X := by
      have hb : b z = unitaryCartanCommutatorPreimage η X := by
        change (s.symm (s V) : A) = unitaryCartanCommutatorPreimage η X
        rw [s.symm_apply_apply]
      calc
        B z = torusAngleMap ι n (a z) + (D * b z - b z * D) := by
          change D * b z + torusAngleMap ι n (a z) + (-(b z)) * D = _
          rw [neg_mul, add_comm (D * b z), add_assoc, sub_eq_add_neg]
        _ = X := by
          rw [hb]
          exact torusAngleMap_add_unitaryLieCommutator η hη.1 hX
    have hr : r z = q - N X := by
      change (k.symm (k R) : Dual) = q - N X
      rw [k.symm_apply_apply]
    change d (N (B z)) + d (r z) = y
    rw [← map_add, hB, hr, add_comm (N X), sub_add_cancel]
    exact d.apply_symm_apply y
  have hmap := hΦ.map_nhds_eq_of_surj hsurj
  rw [hΦ₀] at hmap
  change unitaryLieChamberCutoffTransform μ w cutoff =ᶠ[𝓝 (N D)]
    fun _ => unitaryLieChamberCutoffTransform μ w cutoff (N D)
  have hmap' : map Φ (𝓝 0) = 𝓝 (N D) := by
    have hdmap : map d.symm (𝓝 (d (N D))) = 𝓝 (N D) := by
      simpa only [ContinuousLinearEquiv.coe_toHomeomorph, d.symm_apply_apply] using
        d.symm.toHomeomorph.map_nhds_eq (d (N D))
    rw [← hdmap, ← hmap, Filter.map_map]
    simp only [Function.comp_def, d.symm_apply_apply]
  rw [← hmap']
  change ∀ᶠ z : ChartDomain in 𝓝 0,
    unitaryLieChamberCutoffTransform μ w cutoff (Φ z) =
      unitaryLieChamberCutoffTransform μ w cutoff (N D)
  have hCartan : Tendsto (fun z : ChartDomain => η + a z) (𝓝 0) (𝓝 η) := by
    have hc : Continuous (fun z : ChartDomain => η + a z) := continuous_const.add a.continuous
    simpa only [map_zero, add_zero] using hc.continuousAt (x := (0 : ChartDomain)).tendsto
  have hU : ∀ᶠ z in 𝓝 (0 : ChartDomain), η + a z ∈ unitaryLieRegularPositiveTraceAngles p :=
    hCartan.eventually ((isOpen_unitaryLieRegularPositiveTraceAngles p).mem_nhds hη)
  have hp : ∀ᶠ z in 𝓝 (0 : ChartDomain), Φ z ∈ unitaryLiePositiveDualCone p :=
    (show Tendsto Φ (𝓝 0) (𝓝 (N D)) from hmap'.le).eventually
      ((isOpen_unitaryLiePositiveDualCone p).mem_nhds hη.2)
  have he := hCartan.eventually (eventuallyEq_unitaryLieCartanCutoffTrace μ w hw hθ cutoff hη)
  filter_upwards [hU, hp, he] with z hz hzp hze
  let g := unitaryLieMatrixExp (p := p) (b z) ((mem_unitaryLie_iff _).mp (v z).property)
  have hYp : Y z ∈ unitaryLiePositiveTraceParameters p :=
    unitaryLieMatrixConjugation_mem_positiveTraceParameters g hz.2
  have hr : EqOn (Φ z) (N (Y z)) (unitaryLiePositiveCone p) := by
    intro X hX
    exact add_eq_left.mpr ((u z).property X hX)
  calc
    unitaryLieChamberCutoffTransform μ w cutoff (Φ z) =
        unitaryLieChamberCutoffTransform μ w cutoff (N (Y z)) :=
      unitaryLieChamberCutoffTransform_eq_of_eqOn μ w hw hθ cutoff hzp hYp hr
    _ = unitaryLieCartanCutoffTrace μ w cutoff (η + a z) :=
      unitaryLieChamberCutoffTraceFunction_conj μ w hw hθ cutoff g (torusAngleMap ι n (η + a z))
    _ = unitaryLieChamberCutoffTransform μ w cutoff (N D) := hze

end

end Langlands.RealReductive
