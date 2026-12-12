import Langlands.Analysis.SecondExponentialDifferenceFactor
import Langlands.Geometry.Manifold.SmoothConjugationSplitting
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceEnergy

noncomputable section

open Filter Function MeasureTheory NormedSpace Set
open scoped ContDiff Interval Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

private def sliceAdjoint (a : G) : Fixed(a) →L[ℝ] (E →L[ℝ] E) :=
  (continuousLieAdjoint (G := G) I).comp (Fixed(a)).subtypeL

private def sliceFixedProjection (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) : E →L[ℝ] E :=
  (Fixed(a)).subtypeL.comp ((ContinuousLinearMap.snd ℝ Orbit(a) Fixed(a)).comp
    (fixedExponentialSliceBlockEquiv I a ha).symm.toContinuousLinearMap)

private def sliceOrbitProjection (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) : E →L[ℝ] Orbit(a) :=
  (ContinuousLinearMap.fst ℝ Orbit(a) Fixed(a)).comp
    (fixedExponentialSliceBlockEquiv I a ha).symm.toContinuousLinearMap

/-- The derivative of the conjugation action in right-translated
    coordinates at the translated exponential. -/
def exponentialSliceConjugationOperator (a : G) (Y : Fixed(a)) : E →L[ℝ] E :=
  let B : E →L[ℝ] E := groupTangentConjugation I (translatedCentralizerExponential I a Y)
  1 - B

/-- A lift of the difference between the ambient and fixed-slice
    quadratic symbols through the infinitesimal conjugation map. -/
def exponentialSliceSymbolLift (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (Y : Fixed(a)) : E →L[ℝ] E :=
  let T := sliceAdjoint I a Y
  let P := expDifferenceFactor T
  let R := secondExpDifferenceFactor (-T) - secondExpDifferenceFactor T * expDifferenceFactor (-T)
  (Orbit(a)).subtypeL.comp ((Ring.inverse (exponentialSliceOrbitDerivative I a Y)).comp
    (sliceOrbitProjection I a ha)) - (Ring.inverse P * R).comp (sliceFixedProjection I a ha)

private theorem commute_intervalIntegral {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {u : A} {F : ℝ → A} (hF : Continuous F)
    (h : ∀ t, Commute u (F t)) : Commute u (∫ t in (0 : ℝ)..1, F t) := by
  let L := ContinuousLinearMap.mul ℝ A u
  let R := (ContinuousLinearMap.mul ℝ A).flip u
  change L (∫ t in (0 : ℝ)..1, F t) = R (∫ t in (0 : ℝ)..1, F t)
  rw [← L.intervalIntegral_comp_comm (hF.intervalIntegrable _ _),
    ← R.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)]
  exact congrArg (fun f : ℝ → A => ∫ t in (0 : ℝ)..1, f t) (funext fun t => (h t).eq)

private theorem commute_expDifferenceFactor {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {u v : A} (h : Commute u v) : Commute u (expDifferenceFactor v) := by
  have he : Continuous (exp : A → A) :=
    continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt
  exact commute_intervalIntegral (he.comp (continuous_id.smul continuous_const))
    (fun t => (h.smul_right t).exp_right)

private theorem commute_secondExpDifferenceFactor {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {u v : A} (h : Commute u v) : Commute u (secondExpDifferenceFactor v) :=
  commute_intervalIntegral
    (continuous_id.smul (continuous_expDifferenceFactor.comp (continuous_id.smul continuous_const)))
    (fun t => (commute_expDifferenceFactor (h.smul_right t)).smul_right t)

private theorem contDiff_sliceConjugationOperator (a : G) :
    ContDiff ℝ ∞ (exponentialSliceConjugationOperator I a) := by
  have h : ContMDiff 𝓘(ℝ, Fixed(a)) I ∞ (fun Y : Fixed(a) => translatedCentralizerExponential I a Y) :=
    contMDiff_const.mul ((contMDiff_boundarylessExponential (G := G) I).comp
      (Fixed(a)).subtypeL.contDiff.contMDiff)
  exact contDiff_const.sub ((contMDiff_groupTangentConjugation (G := G) I).comp h).contDiff

private theorem contDiff_exponentialSliceOrbitDerivative (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ContDiff ℝ ∞ (exponentialSliceOrbitDerivative I a) := by
  have heq (Y : Fixed(a)) : exponentialSliceOrbitDerivative I a Y =
      (sliceOrbitProjection I a ha).comp
        ((exponentialSliceConjugationOperator I a Y).comp (Orbit(a)).subtypeL) := by
    ext u : 1
    let M := fixedExponentialSliceBlockEquiv I a ha
    have h : M (exponentialSliceOrbitDerivative I a Y u, 0) =
        exponentialSliceConjugationOperator I a Y u.val := by
      simp only [M, fixedExponentialSliceBlockEquiv_apply, Submodule.coe_zero, add_zero]
      rfl
    change exponentialSliceOrbitDerivative I a Y u =
      (M.symm (exponentialSliceConjugationOperator I a Y u.val)).1
    rw [← h, M.symm_apply_apply]
  rw [funext heq]
  exact contDiff_const.clm_comp ((contDiff_sliceConjugationOperator I a).clm_comp contDiff_const)

private theorem contDiffOn_ringInverse_comp {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {f : F → A} (hf : ContDiff ℝ ∞ f)
    {s : Set F} (hs : ∀ x ∈ s, IsUnit (f x)) :
    ContDiffOn ℝ ∞ (fun x => Ring.inverse (f x)) s := by
  intro x hx
  have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) (hs x hx).unit
  rw [(hs x hx).unit_spec] at h
  exact (h.comp x hf.contDiffAt).contDiffWithinAt

set_option maxHeartbeats 1000000 in
/-- The lift is smooth near the origin and expresses the symbol difference
    as a vector in the image of the infinitesimal conjugation action. -/
theorem exists_exponentialSliceSymbolLift (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ∃ V : Set Fixed(a), IsOpen V ∧ 0 ∈ V ∧ ContDiffOn ℝ ∞ (exponentialSliceSymbolLift I a ha) V ∧
      ∀ Y ∈ V, ∀ v : E,
        let T : E →L[ℝ] E := continuousLieAdjoint (G := G) I Y.val
        let w := ((fixedExponentialSliceBlockEquiv I a ha).symm v).2
        exponentialSliceConjugationOperator I a Y (exponentialSliceSymbolLift I a ha Y v) =
          v - expDifferenceFactor T (expDifferenceFactor (-T) w.val) := by
  let T := sliceAdjoint I a
  let P (Y : Fixed(a)) := expDifferenceFactor (T Y)
  let U := exponentialSliceOrbitDerivative I a
  let V := {Y | IsUnit (U Y)} ∩ {Y | IsUnit (P Y)}
  let : CompleteSpace Orbit(a) := FiniteDimensional.complete ℝ Orbit(a)
  have hU := contDiff_exponentialSliceOrbitDerivative I a ha
  have hP : ContDiff ℝ ∞ P := contDiff_expDifferenceFactor.comp T.contDiff
  have hOpenU := Units.isOpen (R := Orbit(a) →L[ℝ] Orbit(a))
  have hVo : IsOpen V := (hOpenU.preimage hU.continuous).inter (Units.isOpen.preimage hP.continuous)
  have hU₀ : IsUnit (U 0) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (eventually_det_exponentialSliceOrbitDerivative_ne_zero I a ha).self_of_nhds
  have hP₀ : IsUnit (P 0) := by change IsUnit (expDifferenceFactor (T 0)); simp
  refine ⟨V, hVo, ⟨hU₀, hP₀⟩, ?_, ?_⟩
  · have hUi := contDiffOn_ringInverse_comp (A := Orbit(a) →L[ℝ] Orbit(a))
      (f := U) hU (s := V) fun x hx => hx.1
    have hPi := contDiffOn_ringInverse_comp hP (s := V) fun x hx => hx.2
    have hR : ContDiff ℝ ∞ (fun Y : Fixed(a) =>
        secondExpDifferenceFactor (-T Y) - secondExpDifferenceFactor (T Y) * expDifferenceFactor (-T Y)) :=
      (contDiff_secondExpDifferenceFactor.comp T.contDiff.neg).sub
        ((contDiff_secondExpDifferenceFactor.comp T.contDiff).mul
          (contDiff_expDifferenceFactor.comp T.contDiff.neg))
    exact (contDiffOn_const.clm_comp (hUi.clm_comp contDiffOn_const)).sub
      ((hPi.mul hR.contDiffOn).clm_comp contDiffOn_const)
  · intro Y hY v
    let M := fixedExponentialSliceBlockEquiv I a ha
    let u := (M.symm v).1
    let w := (M.symm v).2
    let A : E →L[ℝ] E := groupTangentConjugation I a
    let b := translatedCentralizerExponential I a Y
    let D := exponentialSliceConjugationOperator I a Y
    let S := T Y
    let R := secondExpDifferenceFactor (-S) - secondExpDifferenceFactor S * expDifferenceFactor (-S)
    let C := Ring.inverse (P Y) * R
    let Y₀ : 𝔤 := Y.val
    have hY₀ : A Y.val = Y.val := by
      have h := Y.property
      change A Y.val - Y.val = 0 at h
      exact sub_eq_zero.mp h
    have hAS : Commute A S := by
      apply ContinuousLinearMap.ext
      intro z
      let L : 𝔤 →L[ℝ] 𝔤 := groupTangentConjugation I a
      let S₀ : 𝔤 →L[ℝ] 𝔤 := S
      have hS (q : 𝔤) : S₀ q = ⁅Y₀, q⁆ := continuousLieAdjoint_apply I Y₀ q
      let z₀ : 𝔤 := z
      let z₁ : 𝔤 := L z₀
      let y₁ : 𝔤 := L Y₀
      change L (S₀ z₀) = S₀ z₁
      calc
        _ = L ⁅Y₀, z₀⁆ := congrArg L (hS z₀)
        _ = ⁅y₁, z₁⁆ := groupTangentConjugation_lie I a Y₀ z₀
        _ = ⁅Y₀, z₁⁆ := congrArg (fun X : 𝔤 => ⁅X, z₁⁆) hY₀
        _ = _ := (hS z₁).symm
    have hAP : Commute A (P Y) := commute_expDifferenceFactor hAS
    have hAi : Commute A (Ring.inverse (P Y)) := by
      obtain ⟨Q, hQ⟩ := hY.2
      rw [← hQ, Ring.inverse_unit]
      rw [← hQ] at hAP
      exact hAP.units_inv_right
    have hAC : Commute A C := hAi.mul_right
      ((commute_secondExpDifferenceFactor hAS.neg_right).sub_right
        ((commute_secondExpDifferenceFactor hAS).mul_right (commute_expDifferenceFactor hAS.neg_right)))
    have hw : A w.val = w.val := by
      have h := w.property
      change A w.val - w.val = 0 at h
      exact sub_eq_zero.mp h
    have hB : (groupTangentConjugation I b : E →L[ℝ] E) = A.comp (exp S) := by
      change (groupTangentConjugation I (a * boundarylessOneParameterSubgroup Y₀
        (Multiplicative.ofAdd 1)) : E →L[ℝ] E) = _
      rw [groupTangentConjugation_mul, groupTangentConjugation_boundarylessOneParameterSubgroup I, one_smul]
      rfl
    let K : E →L[ℝ] E := groupTangentConjugation I b
    have hBfix : K (C w.val) = exp S (C w.val) := by
      change (groupTangentConjugation I b : E →L[ℝ] E) (C w.val) = _
      rw [hB]
      have h := DFunLike.congr_fun (hAS.exp_right.mul_right hAC).eq w.val
      change A (exp S (C w.val)) = exp S (C (A w.val)) at h
      rwa [hw] at h
    have hPC : P Y (C w.val) = R w.val := by
      have h := DFunLike.congr_fun (Ring.mul_inverse_cancel_left (P Y) R hY.2) w.val
      exact h
    have hDR : D (C w.val) = -(S * R) w.val := by
      have h := DFunLike.congr_fun (exp_sub_one_eq_mul_expDifferenceFactor S) (C w.val)
      change exp S (C w.val) - C w.val = S (P Y (C w.val)) at h
      calc
        _ = C w.val - K (C w.val) := rfl
        _ = -(exp S (C w.val) - C w.val) := by rw [hBfix, neg_sub]
        _ = _ := by rw [h, hPC]; rfl
    have hDU : D (Ring.inverse (U Y) u).val = (u : E) := by
      have h := DFunLike.congr_fun (Ring.mul_inverse_cancel (U Y) hY.1) u
      exact congrArg Subtype.val h
    have hR := DFunLike.congr_fun (one_sub_expDifferenceFactor_mul_neg S) w.val
    change w.val - P Y (expDifferenceFactor (-S) w.val) = (S * R) w.val at hR
    have hv : u.val + w.val = v := M.apply_symm_apply v
    change D ((Ring.inverse (U Y) u).val - C w.val) = v - P Y (expDifferenceFactor (-S) w.val)
    rw [map_sub, hDR, hDU, ← hR, ← hv]
    abel

end Langlands.Archimedean
