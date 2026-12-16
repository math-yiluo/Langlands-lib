import Langlands.Covering.KazhdanPatterson.KPArchSpectralMoments
import Langlands.Representation.Hecke.NormalizedIndicator
import Langlands.Representation.Unitary.IntegratedConvolutionProof

/-! # The finite Hecke action in the spectral moment identity -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Hecke Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type*} [Group B] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  (ν : Measure B) [IsHaarMeasure ν]
  (σ : B →* (H →L[ℂ] H)) (sn : ∀ b x, ‖σ b x‖ = ‖x‖)
  (sm : ∀ x, AEStronglyMeasurable (fun b => σ b x) ν)

/-- Integrated action of the test function at the finite places. -/
def finiteAction (g : HeckeAlgebra ν) : H →L[ℂ] H :=
  integratedIsometricAction ν σ sn sm g
    (HarmonicAnalysis.SchwartzBruhat.integrable (HeckeAlgebra.toTestFunction ν g) ν)

local notation "Y" => finiteAction ν σ sn sm

theorem finiteAction_commute (g : HeckeAlgebra ν) (T : H →L[ℂ] H)
    (ht : ∀ b, Commute (σ b) T) : Commute (Y g) T :=
  (commute_integratedIsometricAction ν σ sn sm g _ T (fun b => (ht b).symm)).symm

theorem finiteAction_mapsTo (g : HeckeAlgebra ν) (W : Submodule ℂ H) [CompleteSpace W]
    (hw : ∀ b x, x ∈ W → σ b x ∈ W) (x : H) (hx : x ∈ W) : Y g x ∈ W := by
  change (∫ b, g b • σ b x ∂ν) ∈ W
  have hg := HarmonicAnalysis.SchwartzBruhat.integrable (HeckeAlgebra.toTestFunction ν g) ν
  rw [← Submodule.starProjection_eq_self_iff,
    ← W.starProjection.integral_comp_comm (isometricActionIntegrand_integrable ν σ sn sm g hg x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun b =>
    Submodule.starProjection_eq_self_iff.mpr (W.smul_mem _ (hw b x hx)))

variable [IsTopologicalGroup B] [LocallyCompactSpace B] [SecondCountableTopology B]

theorem finiteAction_mul (g g' : HeckeAlgebra ν) : Y (g * g') = Y g * Y g' :=
  (integratedActionConvolution B H ν σ sn sm g g'
    (HarmonicAnalysis.SchwartzBruhat.integrable (HeckeAlgebra.toTestFunction ν g) ν)
    (HarmonicAnalysis.SchwartzBruhat.integrable (HeckeAlgebra.toTestFunction ν g') ν)).2

variable (K : OpenSubgroup B) (hK : IsCompact (K : Set B))
local notation "P" => Y (HeckeAlgebra.normalizedIndicator ν K hK)

theorem finiteAction_rightInvariant (g : HeckeAlgebra ν)
    (hg : ∀ k : K, ∀ b, g (b * k) = g b) : Y g * P = Y g := by
  rw [← finiteAction_mul, HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant ν K hK g hg]

theorem finiteAction_idempotent : P * P = P := by
  rw [← finiteAction_mul, HeckeAlgebra.normalizedIndicator_idempotent]

variable [IsInvInvariant ν]

omit [LocallyCompactSpace B] [SecondCountableTopology B] in
theorem finiteAction_symmetric : (P).IsSymmetric := by
  apply integratedIsometricAction_isSymmetric
  intro b
  by_cases hb : b ∈ K <;> simp [HeckeAlgebra.normalizedIndicator_apply, hb]

namespace IsScaledPowerFamily
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [IsInvInvariant μ] {F : ℕ → G → ℂ} {a : ℝ}
  (h : IsScaledPowerFamily μ F a)
  (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
  {I X : Type*} {L : I → X → ℂ}
local notation "U" => h.integrated π hn hm

/-- Spectral truncation for a family with a common right level at the finite places. -/
theorem finiteLevelMoments (hc : ∀ b g, Commute (σ b) (π g))
    (ht : IsTraceClass (P * U 1)) (W : I → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hw : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hπ : ∀ i g x, x ∈ W i → π g x ∈ W i) (hσ : ∀ i b x, x ∈ W i → σ b x ∈ W i)
    (f : X → HeckeAlgebra ν) (hf : ∀ x, ∀ k : K, ∀ b, f x (b * k) = f x b)
    (hl : ∀ i, ∃ C : ℕ → ℂ, ∀ x k,
      operatorTrace (summandCompression (W i) (Y (f x) * U (2*k+1))) = L i x * C k) :
    HasSpectralMoments H L (fun x k => operatorTrace (Y (f x) * U (2*k+1))) :=
  h.spectralMoments π hn hm P (finiteAction_symmetric ν σ sn sm K hK)
    (fun g => finiteAction_commute ν σ sn sm _ _ (fun b => hc b g)) ht W hw hπ
    (fun i => finiteAction_mapsTo ν σ sn sm _ _ (hσ i)) (fun x => Y (f x))
    (fun x => finiteAction_rightInvariant ν σ sn sm K hK _ (hf x)) hl
end IsScaledPowerFamily
end Langlands.KazhdanPatterson.KPArchRadial
