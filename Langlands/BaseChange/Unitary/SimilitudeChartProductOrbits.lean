import Langlands.BaseChange.Unitary.SimilitudeChartDisintegration

/-! # Integrability of twisted orbits on products -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Restriction to a twisted orbit, as a linear map on test functions. -/
def chartOrbitLinear {G : Type*} [Group G] [TopologicalSpace G] (τ : G →* G) (x : G) :
    SchwartzBruhat G →ₗ[ℂ] (LeftQuotient (twistedCentralizer τ x) → ℂ) where
  toFun F := twistedOrbitFunction τ x (F : G → ℂ)
  map_add' F H := by
    funext z
    induction z using Quotient.inductionOn with
    | h g => rfl
  map_smul' c F := by
    funext z
    induction z using Quotient.inductionOn with
    | h g => rfl

variable {I : Type*} [Fintype I] {G : I → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]

/-- Coordinatewise twists preserve existence of integrable orbital measures
under finite products. -/
theorem HasIntegrableOrbitalMeasure.pi (τ : (∀ i, G i) →* ∀ i, G i)
    (θ : ∀ i, G i →* G i) (x : ∀ i, G i) (hτ : ∀ g i, τ g i = θ i (g i))
    (hθ : ∀ i, Continuous (θ i)) (h : ∀ i, HasIntegrableOrbitalMeasure (θ i) (x i)) :
    HasIntegrableOrbitalMeasure τ x := by
  let T := twistedCentralizer τ x
  let S := fun i => twistedCentralizer (θ i) (x i)
  have hT (g : ∀ i, G i) : g ∈ T ↔ ∀ i, g i ∈ S i := by
    change g⁻¹ * x * τ g = x ↔ ∀ i, (g i)⁻¹ * x i * θ i (g i) = x i
    rw [funext_iff]
    simp only [Pi.mul_apply, Pi.inv_apply, hτ]
  have hS (i) : IsClosed (S i : Set (G i)) := isClosed_twistedCentralizer _ (hθ i) _
  choose μ η hi hr hj hs a ha hf using h
  obtain ⟨m, hm, hm', -, b, hb, hp⟩ :=
    exists_compatible_piLeftQuotient S T hT hS μ η hj hs a ha
  have : ∀ i, T2Space (LeftQuotient (S i)) := fun i => leftQuotient_t2Space _ (hS i)
  have : ∀ i, LocallyCompactSpace (LeftQuotient (S i)) := fun i => leftQuotient_locallyCompactSpace _
  have : ∀ i, SecondCountableTopology (LeftQuotient (S i)) := fun i =>
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap (S i))
  have : ∀ i, (a i).Regular := fun i => (ha i).regular
  have : ∀ i, SigmaFinite (a i) := fun i => inferInstance
  refine ⟨Measure.pi μ, m, inferInstance, inferInstance, hm, hm', b, hb, fun F => ?_⟩
  have hspan : F ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := G))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  change Integrable (chartOrbitLinear τ x F) b
  induction hspan using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f, rfl⟩ := hF
    let Φ (i : I) := twistedOrbitFunction (θ i) (x i) (f i : G i → ℂ)
    have he : chartOrbitLinear τ x (SchwartzBruhat.piTensor f) =
        (fun z => ∏ i, Φ i (z i)) ∘ piLeftQuotientHomeomorph S T hT := by
      funext z
      induction z using Quotient.inductionOn with
      | h g =>
        change (∏ i, f i ((g i)⁻¹ * x i * τ g i)) = ∏ i, f i ((g i)⁻¹ * x i * θ i (g i))
        simp only [hτ]
    rw [he]
    exact hp.integrable_comp_of_integrable (Integrable.fintype_prod_dep (fun i => hf i (f i)))
  | zero => rw [map_zero]; exact integrable_zero _ _ _
  | add F H _ _ hF hH => rw [map_add]; exact hF.add hH
  | smul c F _ hF => rw [map_smul]; exact hF.smul c

end Langlands.BaseChange.Unitary
