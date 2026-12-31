import Langlands.Stabilization.Ordinary.Spectral.ProjectedTypes
import Langlands.Stabilization.Ordinary.Spectral.LevelDensity

/-! Common compression for measures invariant under a compact subgroup. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open private orbit includeTest include_apply continuous_coefficients from
  Langlands.Stabilization.Ordinary.Spectral.KernelRank
open private convolution shifted shifted_apply left_conv vector from
  Langlands.Stabilization.Ordinary.Spectral.ProjectedTypes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (K : Subgroup G) (f : C_c(G, ℂ)) (π : UnitaryClass G)

/-- Invariance only along the left compact action. -/
def LeftInvariant (μ : Measure G) : Prop :=
  ∀ k : K, MeasurePreserving (fun g => k.val * g) μ μ

private theorem equivariant (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (hμ : LeftInvariant K μ)
    (x : π.model.P.space) (k : K) (b : (orbit K f).toSubmodule) :
    π.integratedLinear μ (includeTest K f ((orbit K f).toRepresentation k b)) x =
      UnitaryOrbit.action π.model k.val (π.integratedLinear μ (includeTest K f b) x) := by
  let g := includeTest K f b
  let h := includeTest K f ((orbit K f).toRepresentation k b)
  have hc : Continuous (fun y => π.model.act y x) :=
    continuous_induced_rng.mpr (π.model.continuous x.val)
  have hi : Integrable (fun y => g y • π.model.act y x) μ :=
    (g.continuous.smul hc).integrable_of_hasCompactSupport g.hasCompactSupport.smul_right
  change π.model.integrated μ h x = UnitaryOrbit.action π.model k.val (π.model.integrated μ g x)
  rw [UnitaryModel.integrated_apply, UnitaryModel.integrated_apply,
    ← (UnitaryOrbit.action π.model k.val).integral_comp_comm hi,
    ← (hμ k).integral_comp (Homeomorph.mulLeft k.val).measurableEmbedding
      (fun y => h y • π.model.act y x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he : h (k.val * y) = g y := by
    unfold h g
    rw [include_apply, include_apply]
    change b.val (k.val⁻¹ * (k.val * y)) = b.val y
    rw [inv_mul_cancel_left]
  change h (k.val * y) • UnitaryOrbit.action π.model (k.val * y) x =
    UnitaryOrbit.action π.model k.val (g y • UnitaryOrbit.action π.model y x)
  rw [he, map_mul, map_smul]
  rfl

variable (hf : IsFiniteVector (left K) (f : G → ℂ))
    (ha : IsAdmissibleGKModule (linearRepresentation ((UnitaryOrbit.action π.model).comp K.subtype)))

include hf ha in
/-- A single compression works for all such measures, including singular ones. -/
theorem common_image : ∃ E : Submodule ℂ π.model.P.space, FiniteDimensional ℂ E ∧
    ∀ (μ : Measure G) [IsFiniteMeasureOnCompacts μ], LeftInvariant K μ →
      (π.integratedLinear μ f).range ≤ E := by
  let S := orbit K f
  let : FiniteDimensional ℂ S.toSubmodule := hf
  let ρ := linearRepresentation ((UnitaryOrbit.action π.model).comp K.subtype)
  let W := S.toRepresentation.IntertwiningMap ρ
  let : FiniteDimensional ℂ W := finiteDimensional_intertwiningMap_of_isAdmissible
    S.toRepresentation ρ (continuous_coefficients K f hf) ha
  let b : S.toSubmodule := ⟨f,self_mem_orbitSpan _ _⟩
  let ev : W →ₗ[ℂ] π.model.P.space :=
    { toFun := fun T => T b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ev.range,inferInstance,?_⟩
  rintro μ _ hμ _ ⟨x,rfl⟩
  let T := (ContinuousLinearMap.apply ℂ (↥π.model.P.space) x).toLinearMap.comp
    ((π.integratedLinear μ).comp (includeTest K f))
  let e : W := T.intertwiningMap_of_isIntertwiningMap _ _ (equivariant K f π μ hμ x)
  refine ⟨e,?_⟩
  change π.integratedLinear μ (includeTest K f b) x = π.integratedLinear μ f x
  rw [show includeTest K f b = f from CompactlySupportedContinuousMap.ext (include_apply K f b)]

include hf ha in
theorem common_trace : ∃ a : C_c(G, ℂ),
    ∀ (μ : Measure G) [IsFiniteMeasureOnCompacts μ], LeftInvariant K μ →
      operatorTrace (π.integratedLinear μ f) = ∫ g, a g ∂μ := by
  obtain ⟨E,hE,h⟩ := common_image K f π hf ha
  let e := stdOrthonormalBasis ℂ E
  let v (i) := (e i).val
  let a (i) (g : G) := f g * ⟪v i,π.model.act g (v i)⟫_ℂ
  have hc (i) : Continuous (fun g => π.model.act g (v i)) :=
    continuous_induced_rng.mpr (π.model.continuous (v i).val)
  have ha' (i) : Continuous (a i) := f.continuous.mul (continuous_const.inner (hc i))
  have hs (i) : HasCompactSupport (a i) := f.hasCompactSupport.mul_right
  refine ⟨∑ i, (⟨⟨a i,ha' i⟩,hs i⟩ : C_c(G, ℂ)),?_⟩
  intro μ _ hμ
  let T := π.integratedLinear μ f
  let R := T.codRestrict E (fun x => h μ hμ ⟨x,rfl⟩)
  have he : T = E.subtypeL.comp R := rfl
  change operatorTrace T = _
  rw [he]
  refine (operatorTrace_finite_compression (M := ↥E) (H := ↥π.model.P.space)
    E.subtypeL R).2.trans ((operatorTrace_eq_sum_diagonal e _).trans ?_)
  simp only [CompactlySupportedContinuousMap.sum_apply]
  change _ = ∫ g, ∑ i, a i g ∂μ
  rw [integral_finsetSum _ fun i _ => (ha' i).integrable_of_hasCompactSupport (hs i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Integrable (fun g => f g • π.model.act g (v i)) μ :=
    (f.continuous.smul (hc i)).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  change ⟪v i,π.model.integrated μ f (v i)⟫_ℂ = ∫ g, a i g ∂μ
  rw [UnitaryModel.integrated_apply, ← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun g => inner_smul_right _ _ _)

include hf in
theorem triple_finite [LocallyCompactSpace G] (dg : Measure G) [dg.IsHaarMeasure]
    (b c : C_c(G, ℂ)) : IsFiniteVector (left K)
      (compactlySupportedMulConvolution dg (compactlySupportedMulConvolution dg f b) c : G → ℂ) := by
  let : FiniteDimensional ℂ (orbit K f).toSubmodule := hf
  let T : C_c(G, ℂ) →ₗ[ℂ] (G → ℂ) := ⟨⟨fun g => g,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let a := T.comp (((convolution dg).flip c).comp (((convolution dg).flip b).comp (includeTest K f)))
  apply Submodule.finiteDimensional_of_le (S₂ := a.range)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨vector K f k,funext fun x => ?_⟩
  exact left_conv dg (convolution dg f b) (convolution dg (shifted K f k) b) c k.val⁻¹
    (left_conv dg f (shifted K f k) b k.val⁻¹ (shifted_apply K f k)) x

end Langlands.Stabilization.Ordinary.Spectral.KernelRank

#check Langlands.Stabilization.Ordinary.Spectral.KernelRank.LeftInvariant
