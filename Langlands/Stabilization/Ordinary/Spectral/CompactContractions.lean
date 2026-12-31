import Langlands.Stabilization.Ordinary.Spectral.CompactMeasureTrace

/-! A local image bound uniform in the fibre measure and both right convolution factors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5400

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors
open Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open private orbit includeTest include_apply continuous_coefficients from
  Langlands.Stabilization.Ordinary.Spectral.KernelRank
open private convolution left_conv from Langlands.Stabilization.Ordinary.Spectral.ProjectedTypes
open private equivariant from Langlands.Stabilization.Ordinary.Spectral.CompactMeasureTrace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} (f : C_c(G, ℂ)) {D : Type*} [Group D] (i : D →* K)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (ρ : D →* (H →L[ℂ] H))

private abbrev restricted : Representation ℂ D (orbit K f).toSubmodule :=
  (orbit K f).toRepresentation.comp i

private def evaluate : (restricted f i).IntertwiningMap (linearRepresentation ρ) →ₗ[ℂ] H where
  toFun T := T ⟨f,self_mem_orbitSpan _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluate all intertwiners from the restricted orbit span at the outer kernel. -/
def localImage : Submodule ℂ H := (evaluate f i ρ).range

theorem localImage_finite [TopologicalSpace D] (hi : Continuous i)
    (hf : IsFiniteVector (left K) (f : G → ℂ)) (ha : IsAdmissibleGKModule (linearRepresentation ρ)) :
    FiniteDimensional ℂ (localImage f i ρ) := by
  let : FiniteDimensional ℂ (orbit K f).toSubmodule := hf
  let : FiniteDimensional ℂ ((restricted f i).IntertwiningMap (linearRepresentation ρ)) :=
    finiteDimensional_intertwiningMap_of_isAdmissible (restricted f i) (linearRepresentation ρ)
      (fun b l => (continuous_coefficients K f hf b l).comp hi) ha
  unfold localImage
  infer_instance

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (π : UnitaryClass G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (hμ : LeftInvariant K μ)

include hμ in
private theorem integral_shift (g h : C_c(G, ℂ)) (k : K) (he : ∀ y, h y = g (k.val⁻¹ * y))
    (x : π.model.P.space) : π.integratedLinear μ h x =
      UnitaryOrbit.action π.model k.val (π.integratedLinear μ g x) := by
  let u : (orbit K g).toSubmodule := ⟨g,self_mem_orbitSpan _ _⟩
  have h1 : includeTest K g u = g := CompactlySupportedContinuousMap.ext (include_apply K g u)
  have h2 : includeTest K g ((orbit K g).toRepresentation k u) = h := by
    refine CompactlySupportedContinuousMap.ext fun y => ?_
    rw [include_apply, he]
    rfl
  simpa only [h1,h2] using equivariant K g π μ hμ x k u

include hμ in
/-- A contraction intertwining just the given compact action sends the integrated
triple convolution into the space fixed by its outer kernel and the local action. -/
theorem mem_localImage [LocallyCompactSpace G] (dg : Measure G) [dg.IsHaarMeasure]
    (b c : C_c(G, ℂ)) (l : π.model.P.space →ₗ[ℂ] H)
    (hl : ∀ k x, l (UnitaryOrbit.action π.model (i k).val x) = ρ k (l x)) (x : π.model.P.space) :
    l (π.integratedLinear μ
      (compactlySupportedMulConvolution dg (compactlySupportedMulConvolution dg f b) c) x) ∈
      localImage f i ρ := by
  let R := ((convolution dg).flip c).comp (((convolution dg).flip b).comp (includeTest K f))
  let T := l.comp ((ContinuousLinearMap.apply ℂ (↥π.model.P.space) x).toLinearMap.comp
    ((π.integratedLinear μ).comp R))
  have ht : ∀ k u, T (restricted f i k u) = linearRepresentation ρ k (T u) := by
    intro k u
    change l (π.integratedLinear μ (R (restricted f i k u)) x) = ρ k (l (π.integratedLinear μ (R u) x))
    rw [← hl]
    apply congrArg l
    refine integral_shift π μ hμ _ _ (i k) ?_ x
    let g := includeTest K f u
    let h := includeTest K f (restricted f i k u)
    have he (y : G) : h y = g ((i k).val⁻¹ * y) := by
      unfold h g
      rw [include_apply, include_apply]
      rfl
    exact left_conv dg (convolution dg g b) (convolution dg h b) c (i k).val⁻¹
      (left_conv dg g h b (i k).val⁻¹ he)
  let e := T.intertwiningMap_of_isIntertwiningMap (restricted f i) (linearRepresentation ρ) ht
  refine ⟨e,?_⟩
  let u : (orbit K f).toSubmodule := ⟨f,self_mem_orbitSpan _ _⟩
  change l (π.integratedLinear μ (compactlySupportedMulConvolution dg
    (compactlySupportedMulConvolution dg (includeTest K f u) b) c) x) = _
  rw [show includeTest K f u = f from CompactlySupportedContinuousMap.ext (include_apply K f u)]

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
