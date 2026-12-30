import Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Representation.Archimedean.CompactRepresentativeDensity
import Langlands.Representation.Archimedean.StandardModule

/-! Inserting a compact average inside a matrix coefficient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Langlands.Archimedean Langlands.CompactRepresentativeWeights
open Langlands.FiniteVectors

namespace Langlands.Stabilization.Ordinary.Spectral.CompactInsertion

variable {K H : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (dk : Measure K) [dk.IsHaarMeasure] (ρ : K →* (H →L[ℂ] H))
    (hc : ∀ b, Continuous fun k => ρ k b)
    (ha : IsAdmissibleGKModule (linearRepresentation ρ))

omit [IsTopologicalGroup K] [T2Space K] [CompleteSpace H] in
include hc in
private theorem integrable (b : H) (w : C(K, ℂ)) : Integrable (fun k => w k • ρ k b) dk :=
  (w.continuous.smul (hc b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Hold the vector fixed and vary the weight. -/
def average (b : H) : C(K, ℂ) →ₗ[ℂ] H where
  toFun w := ∫ k, w k • ρ k b ∂dk
  map_add' a c := by
    simp only [ContinuousMap.add_apply, add_smul]
    exact integral_add (integrable dk ρ hc b a) (integrable dk ρ hc b c)
  map_smul' a w := by simp [integral_smul, ← smul_smul]

omit [T2Space K] in
private theorem equivariant (b : H) (k : K) (w : C(K, ℂ)) :
    average dk ρ hc b (leftRegular k w) = ρ k (average dk ρ hc b w) := by
  change (∫ x, w (k⁻¹ * x) • ρ x b ∂dk) = ρ k (∫ x, w x • ρ x b ∂dk)
  rw [← (ρ k).integral_comp_comm (integrable dk ρ hc b w),
    ← integral_mul_left_eq_self (μ := dk) (fun x => w (k⁻¹ * x) • ρ x b) k]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [inv_mul_cancel_left, map_mul, map_smul]
  rfl

omit [MeasurableSpace K] [BorelSpace K] [T2Space K] in
private theorem coefficients (a : C(K, ℂ)) (ha : a ∈ finiteWeights (K := K))
    (b : (orbitSubrepresentation leftRegular a).toSubmodule)
    (l : (orbitSubrepresentation leftRegular a).toSubmodule →ₗ[ℂ] ℂ) :
    Continuous fun k => l ((orbitSubrepresentation leftRegular a).toRepresentation k b) := by
  let : FiniteDimensional ℂ (orbitSubrepresentation leftRegular a).toSubmodule :=
    (mem_finiteWeights a).mp ha
  refine l.continuous_of_finiteDimensional.comp ?_
  have h : Continuous (fun k : K => leftRegular k b.val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact b.val.continuous.comp (continuous_fst.inv.mul continuous_snd)
  exact h.subtype_mk _

include ha in
omit [T2Space K] in
/-- For a fixed representative weight, all averages belong to one finite-dimensional
space, independently of the vector being averaged. -/
theorem finite_image {a : C(K, ℂ)} (h : a ∈ finiteWeights (K := K)) :
    ∃ E : Submodule ℂ H, FiniteDimensional ℂ E ∧ ∀ b, average dk ρ hc b a ∈ E := by
  let U := orbitSubrepresentation leftRegular a
  let : FiniteDimensional ℂ U.toSubmodule := (mem_finiteWeights a).mp h
  let W := U.toRepresentation.IntertwiningMap (linearRepresentation ρ)
  let : FiniteDimensional ℂ W := finiteDimensional_intertwiningMap_of_isAdmissible
    U.toRepresentation (linearRepresentation ρ) (coefficients a h) ha
  let u : U.toSubmodule := ⟨a,self_mem_orbitSpan _ _⟩
  let ev : W →ₗ[ℂ] H :=
    { toFun := fun T => T u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ev.range,inferInstance,fun b => ?_⟩
  let T := (average dk ρ hc b).comp U.toSubmodule.subtype
  let j : W := T.intertwiningMap_of_isIntertwiningMap _ _
    (fun k w => equivariant dk ρ hc b k w.val)
  exact ⟨j,rfl⟩

include dk hc ha in
/-- A single finite-dimensional subspace suffices for every input vector and
all continuous functionals whose compact coefficients belong to `W`. -/
theorem insert [dk.InnerRegularCompactLTTop] (W : Submodule ℂ (K → ℂ)) (hw : W.FG) :
    ∃ E : Submodule ℂ H, FiniteDimensional ℂ E ∧ ∀ b : H, ∃ z : E,
      ∀ l : H →L[ℂ] ℂ, (fun k => l (ρ k b)) ∈ W → l z.val = l b := by
  obtain ⟨a,ha',he⟩ := CompactReproduction.reproduce dk (dense_finiteWeights_of_haar dk) W hw
  obtain ⟨E,hE,hi⟩ := finite_image dk ρ hc ha ha'
  refine ⟨E,hE,fun b => ⟨⟨_,hi b⟩,fun l hl => ?_⟩⟩
  change l (∫ k, a k • ρ k b ∂dk) = l b
  rw [← l.integral_comp_comm (integrable dk ρ hc b a)]
  simp only [map_smul, smul_eq_mul]
  rw [he (fun k => l (ρ k b)) (l.continuous.comp (hc b)) hl, map_one]
  rfl

end Langlands.Stabilization.Ordinary.Spectral.CompactInsertion
