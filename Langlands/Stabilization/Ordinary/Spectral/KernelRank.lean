import Langlands.Stabilization.Ordinary.Spectral.LevelCorners
import Langlands.Representation.Archimedean.AdmissibleGKInflation

/-! # Finite rank of level kernels from admissibility -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v

namespace KernelRank

variable {G : Type u} [Group G] (K : Subgroup G)

/-- Left translations on scalar functions with pointwise vector space structure. -/
def left : Representation ℂ K (G → ℂ) where
  toFun k :=
    { toFun := fun f y => f ((k.val)⁻¹ * y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    refine LinearMap.ext fun f => funext fun y => ?_
    change f ((1 : K).val⁻¹ * y) = f y
    simp
  map_mul' k h := by
    refine LinearMap.ext fun f => funext fun y => ?_
    change f ((k * h).val⁻¹ * y) = f (h.val⁻¹ * (k.val⁻¹ * y))
    simp [mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] (f : C_c(G, ℂ))

private abbrev orbit := orbitSubrepresentation (left K) (f : G → ℂ)

private theorem compact (b : (orbit K f).toSubmodule) :
    ∃ g : C_c(G, ℂ), (g : G → ℂ) = b.val := by
  let T : C_c(G, ℂ) →ₗ[ℂ] (G → ℂ) := ⟨⟨fun g => g,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have h : (orbit K f).toSubmodule ≤ T.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨⟨fun y => f (k.val⁻¹ * y), f.continuous.comp (continuous_const.mul continuous_id)⟩,
      f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft k.val⁻¹)⟩,rfl⟩
  exact h b.property

private def includeTest : (orbit K f).toSubmodule →ₗ[ℂ] C_c(G, ℂ) where
  toFun b := (compact K f b).choose
  map_add' b c := by
    refine CompactlySupportedContinuousMap.ext fun y => ?_
    change (compact K f (b+c)).choose y = (compact K f b).choose y + (compact K f c).choose y
    rw [congrFun (compact K f (b+c)).choose_spec, congrFun (compact K f b).choose_spec,
      congrFun (compact K f c).choose_spec]
    rfl
  map_smul' a b := by
    refine CompactlySupportedContinuousMap.ext fun y => ?_
    change (compact K f (a • b)).choose y = a • (compact K f b).choose y
    rw [congrFun (compact K f (a • b)).choose_spec, congrFun (compact K f b).choose_spec]
    rfl

private theorem include_apply (b : (orbit K f).toSubmodule) (y : G) :
    includeTest K f b y = b.val y := congrFun (compact K f b).choose_spec y

private theorem continuous_coefficients (hf : IsFiniteVector (left K) (f : G → ℂ))
    (b : (orbit K f).toSubmodule) (l : (orbit K f).toSubmodule →ₗ[ℂ] ℂ) :
    Continuous fun k => l ((orbit K f).toRepresentation k b) := by
  let : FiniteDimensional ℂ (orbit K f).toSubmodule := hf
  refine l.continuous_of_finiteDimensional.comp ?_
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro y
  change Continuous fun k : K => b.val (k.val⁻¹ * y)
  rw [← (compact K f b).choose_spec]
  exact (compact K f b).choose.continuous.comp (continuous_subtype_val.inv.mul continuous_const)

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] (π : UnitaryClass.{u,v} G)

private theorem intertwine (x : π.model.P.space) (k : K) (b : (orbit K f).toSubmodule) :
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
    ← integral_mul_left_eq_self (μ := μ) (fun y => h y • π.model.act y x) k.val]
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

/-- The orbit of the kernel is finite dimensional. Each vector of the
Hilbert space gives an intertwiner out of this same finite orbit span. -/
theorem finite (hf : IsFiniteVector (left K) (f : G → ℂ))
    (ha : IsAdmissibleGKModule (linearRepresentation ((UnitaryOrbit.action π.model).comp K.subtype))) :
    FiniteDimensional ℂ (π.integratedLinear μ f).range := by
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
  have hb : includeTest K f b = f := CompactlySupportedContinuousMap.ext (include_apply K f b)
  apply Submodule.finiteDimensional_of_le (S₂ := ev.range)
  rintro _ ⟨x,rfl⟩
  let T := (ContinuousLinearMap.apply ℂ (↥π.model.P.space) x).toLinearMap.comp
    ((π.integratedLinear μ).comp (includeTest K f))
  let e : W := T.intertwiningMap_of_isIntertwiningMap _ _ (intertwine K f μ π x)
  refine ⟨e,?_⟩
  change π.integratedLinear μ (includeTest K f b) x = π.integratedLinear μ f x
  rw [hb]

end KernelRank
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.KernelRank.finite
