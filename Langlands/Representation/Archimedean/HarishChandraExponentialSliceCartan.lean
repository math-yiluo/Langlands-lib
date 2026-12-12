import Langlands.Algebra.ComplexifiedCartan
import Langlands.Representation.Archimedean.HarishChandraRegularFixedCartan

noncomputable section

open Filter LieAlgebra LieSubalgebra MeasureTheory Module NormedSpace
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" g ")" => realAdjointFixedSubalgebra I g
local notation "D(" g ")" => conjugationDifference I g

open private fixed_inter_engel_eq_map from
  Langlands.Representation.Archimedean.HarishChandraExponentialFixedSpace
open private isCompl_adjoint_fixed from Langlands.Representation.Archimedean.HarishChandraFixedSliceForm

set_option backward.isDefEq.respectTransparency false in
/-- The generalized fixed space of the translated group exponential is the
    image of the Engel subalgebra of the fixed Lie algebra parameter. -/
theorem eventually_generalizedFixedSpace_translatedCentralizerExponential (a : G)
    (ha : IsCompl (LinearMap.range (D(a))) (LinearMap.ker (D(a)))) :
    ∀ᶠ Y : F(a) in 𝓝 0,
      Module.End.maxGenEigenspace
        (groupTangentConjugation I (translatedCentralizerExponential I a Y)).toLinearMap 1 =
      ((engel ℝ Y).map (F(a)).incl).toSubmodule := by
  let A : E →L[ℝ] E := groupTangentConjugation I a
  let B : F(a) →L[ℝ] E →L[ℝ] E :=
    (continuousLieAdjoint (G := G) I).comp (F(a)).toSubmodule.subtypeL
  have hA : IsCompl (LinearMap.range (A - 1).toLinearMap) (LinearMap.ker (A - 1).toLinearMap) :=
    isCompl_adjoint_fixed I a ha
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by
    have hc : Tendsto B (𝓝 0) (𝓝 (B 0)) := B.continuous.continuousAt
    rwa [map_zero] at hc
  filter_upwards [hB.eventually (eventually_maxGenEigenspace_mul_exp_one_eq A hA)] with Y hY
  have hAY : Commute A (B Y) := by
    apply ContinuousLinearMap.ext
    intro z
    change groupTangentConjugation I a (continuousLieAdjoint (G := G) I (Y : 𝔤) z) =
      continuousLieAdjoint (G := G) I (Y : 𝔤) (groupTangentConjugation I a z)
    have hfix : groupTangentConjugation I a (Y : 𝔤) = (Y : 𝔤) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp Y.property)
    rw [continuousLieAdjoint_apply, groupTangentConjugation_lie I a, hfix, continuousLieAdjoint_apply]
  have hShift : groupTangentConjugation I (translatedCentralizerExponential I a Y) = A * exp (B Y) := by
    rw [translatedCentralizerExponential, groupTangentConjugation_mul,
      groupTangentConjugation_boundarylessOneParameterSubgroup I, one_smul]
    rfl
  have hAd : (B Y).toLinearMap = ad ℝ 𝔤 (Y : 𝔤) :=
    LinearMap.ext fun z => continuousLieAdjoint_apply I (Y : 𝔤) z
  have hchange := congrArg (fun T : Module.End ℝ E => (A - 1).toLinearMap.ker ⊓ T.maxGenEigenspace 0) hAd
  rw [hShift]
  exact (hY hAY).trans (hchange.trans (fixed_inter_engel_eq_map I a Y))

/-- The centralizer of the parameter within the base fixed Lie algebra. -/
def exponentialSliceCartan (a : G) (Y : F(a)) : LieSubalgebra ℝ (F(a)) :=
  adjointCentralizer (K := ℝ) Y

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 1500000 in
/-- On a small exponential slice the Lie algebra centralizer of a regular
    parameter is Cartan, and its image is the group adjoint fixed Cartan
    at the translated exponential. -/
theorem eventually_exponentialSliceCartan_of_isRegular
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (ha : IsCompl (LinearMap.range (D(a))) (LinearMap.ker (D(a)))) :
    ∀ᶠ Y : F(a) in 𝓝 0, LieAlgebra.IsRegular ℝ Y →
      let b := translatedCentralizerExponential I a Y
      let C := exponentialSliceCartan I a Y
      (ad ℝ 𝔤 (Y : 𝔤)).IsSemisimple ∧ (ad ℝ (F(a)) Y).IsSemisimple ∧
      C.IsCartanSubalgebra ∧ F(b) = C.map (F(a)).incl ∧
      (F(b)).complexification.IsCartanSubalgebra := by
  have hGen := eventually_generalizedFixedSpace_translatedCentralizerExponential I a ha
  have hreg := eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
    I hclass μ a ha
  filter_upwards [hGen, hreg] with Y hY hregY
  intro hreg'
  dsimp only
  let b := translatedCentralizerExponential I a Y
  let C := exponentialSliceCartan I a Y
  have hb : IsHarishChandraRegular I b := hregY.mpr hreg'
  have hsplit := (hasSplitAbelianAdjointFixedSpace_of_isHarishChandraRegular I hclass μ b hb).1
  let A := (groupTangentConjugation I b : E →L[ℝ] E).toLinearMap
  have hA : IsCompl (LinearMap.range (A - 1)) (LinearMap.ker (A - 1)) :=
    isCompl_adjoint_fixed I b hsplit
  have hK : Module.End.maxGenEigenspace A 1 = (F(b)).toSubmodule := by
    rw [Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero, one_smul,
      maxGenEigenspace_zero_eq_ker_of_isCompl_range_ker _ hA]
    rfl
  have hFe : F(b) = (engel ℝ Y).map (F(a)).incl :=
    LieSubalgebra.toSubmodule_injective (hK.symm.trans hY)
  have hYfix : (Y : 𝔤) ∈ F(b) := by
    rw [hFe]
    exact ⟨Y, self_mem_engel ℝ Y, rfl⟩
  obtain ⟨htoral, hCartan, _, _⟩ := realAdjointFixedSubalgebra_cartan_of_isHarishChandraRegular I hclass μ hb
  have hS : (ad ℝ 𝔤 (Y : 𝔤)).IsSemisimple := htoral.2 ⟨Y, hYfix⟩
  have hSinv : (F(a)).toSubmodule ∈ (ad ℝ 𝔤 (Y : 𝔤)).invtSubmodule :=
    fun _ hz => (F(a)).lie_mem Y.2 hz
  have hS₀ : (ad ℝ (F(a)) Y).IsSemisimple := hS.restrict hSinv
  have hE : engel ℝ Y = C := engel_eq_adjointCentralizer_of_isSemisimple hS₀
  have hCC : C.IsCartanSubalgebra := hE ▸ isCartanSubalgebra_engel_of_isRegular hreg'
  have hFC : F(b) = C.map (F(a)).incl := hE ▸ hFe
  exact ⟨hS, hS₀, hCC, hFC,
    isCartanSubalgebra_complexification hCartan ⟨htoral.1⟩⟩

end Langlands.Archimedean
