import Langlands.Analysis.BoundarylessManifoldWeightedIntegral
import Langlands.Analysis.CompactSubgroupAverageDuality
import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.Representation.CompactRepresentativeWeights

/-! # Compact left averages of smooth tests -/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.CompactAverage MeasureTheory Set
open scoped ContDiff Manifold Pointwise Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]

/-- Averaging left translates of a smooth compactly supported test against
a continuous weight on a compact subgroup, as a linear map in the weight. -/
def leftAverageManifoldTest (f : ManifoldTestFunction I G) :
    C(K, ℂ) →ₗ[ℂ] ManifoldTestFunction I G := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let L := weightLinearMap (C := K) (ψ := (f : G → ℂ)) ν f.contMDiff.continuous
  refine
    { toFun := fun a ↦ ⟨weightedAverage ν a f, ?_, hasCompactSupport_weightedAverage ν a
        f.hasCompactSupport⟩
      map_add' := fun a b ↦ ?_
      map_smul' := fun c a ↦ ?_ }
  · have hs : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞
        (fun p : G × G ↦ (f : G → ℂ) (p.2⁻¹ * p.1)) :=
      f.contMDiff.comp ((contMDiff_inv I ∞).comp contMDiff_snd |>.mul contMDiff_fst)
    change ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : G ↦ ∫ k : K, a k * (f : G → ℂ) ((k : G)⁻¹ * x) ∂ν)
    simpa only [ContinuousMap.coe_mk, smul_eq_mul, mul_comm] using
      contMDiff_boundarylessWeightedIntegral I ν a ⟨Subtype.val, continuous_subtype_val⟩ I _ hs
  · apply Subtype.ext
    exact congrArg (fun h : C(G, ℂ) ↦ (h : G → ℂ)) (L.map_add a b)
  · apply Subtype.ext
    exact congrArg (fun h : C(G, ℂ) ↦ (h : G → ℂ)) (L.map_smul c a)

set_option linter.unusedSectionVars false in
@[simp]
theorem leftAverageManifoldTest_apply (f : ManifoldTestFunction I G) (a : C(K, ℂ)) (x : G) :
    (leftAverageManifoldTest I ν f a : G → ℂ) x =
      ∫ k, a k * (f : G → ℂ) ((k : G)⁻¹ * x) ∂ν := rfl

set_option linter.unusedSectionVars false in
/-- With a left-invariant measure on the compact subgroup, translation of the
averaged test agrees with translation of the weight. -/
theorem leftAverageManifoldTest_leftRegular [ν.IsMulLeftInvariant]
    (f : ManifoldTestFunction I G) (a : C(K, ℂ)) (k : K) :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    leftAverageManifoldTest I ν f (Langlands.CompactRepresentativeWeights.leftRegular k a) =
      leftTranslateManifoldTest I (k : G) (leftAverageManifoldTest I ν f a) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  apply Subtype.ext
  funext x
  change weightedAverage ν (fun c : K ↦ a (k⁻¹ * c)) f x =
    weightedAverage ν a f ((k : G)⁻¹ * x)
  simpa only [Subgroup.coe_inv] using (weightedAverage_mul_left ν a f k⁻¹ x).symm

/-- Integrating a left-averaged test applies the compact weighted orbit
operator to the output of the original integrated test. -/
theorem integratedManifoldTestAction_leftAverageManifoldTest
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : G →* (V →L[ℂ] V)) (hπ : IsContinuousRepresentation π) (μ : Measure G) [μ.IsHaarMeasure]
    (f : ManifoldTestFunction I G) (a : C(K, ℂ)) :
    integratedManifoldTestAction I π hπ μ (leftAverageManifoldTest I ν f a) =
      (compactWeightedOrbit ν π hπ ⟨Subtype.val, continuous_subtype_val⟩ a).comp
        (integratedManifoldTestAction I π hπ μ f) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  ext v
  let F (x : G) (k : K) : V := (a k * (f : G → ℂ) ((k : G)⁻¹ * x)) • π x v
  have hi : Integrable (uncurry F) (μ.prod ν) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((a.continuous.comp continuous_snd).mul (f.contMDiff.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))).smul
        (hπ.comp (continuous_fst.prodMk continuous_const))
    · apply HasCompactSupport.intro
        (((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).mul
          f.hasCompactSupport).prod isCompact_univ)
      rintro ⟨x, k⟩ hx
      have hz : (f : G → ℂ) ((k : G)⁻¹ * x) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hk
        exact hx ⟨⟨k, k.2, _, hk, by simp⟩, mem_univ _⟩
      simp [F, hz]
  simp only [ContinuousLinearMap.comp_apply, compactWeightedOrbit_apply]
  calc
    _ = ∫ x, ∫ k, F x k ∂ν ∂μ := by
      rw [integratedManifoldTestAction_apply]
      apply integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [leftAverageManifoldTest_apply, ← integral_smul_const]
    _ = ∫ k, ∫ x, F x k ∂μ ∂ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      simp only [F, mul_smul, integral_smul, ← leftTranslateManifoldTest_apply I]
      rw [← integratedManifoldTestAction_apply I π hπ μ,
        integratedManifoldTestAction_leftTranslate I π hπ μ]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMap.coe_mk]

/-- The compact left averaging identity for an irreducible unitary representation. -/
theorem IrreducibleUnitaryHilbertRepresentation.integratedAction_leftAverageManifoldTest
    (μ : Measure G) [μ.IsHaarMeasure] (π : IrreducibleUnitaryHilbertRepresentation G K)
    (f : ManifoldTestFunction I G) (a : C(K, ℂ)) :
    π.integratedAction I μ (leftAverageManifoldTest I ν f a) =
      (compactWeightedOrbit ν π.action π.continuous_action
        ⟨Subtype.val, continuous_subtype_val⟩ a).comp (π.integratedAction I μ f) :=
  integratedManifoldTestAction_leftAverageManifoldTest I ν π.action π.continuous_action μ f a

end Langlands.Archimedean
