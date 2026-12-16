import Langlands.Covering.KazhdanPatterson.KPArchProductAction
import Langlands.Analysis.HilbertSchmidtProductTraceClassProof

/-! # Spectral moments for global integral operators -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Hecke Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {G B E : Type*} [Group G] [Group B] [Group E]
  [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] (q : ProductAssembly G B E)
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [LocallyCompactSpace B]
  (μ : Measure G) (ν : Measure B) [IsHaarMeasure μ] [IsHaarMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : E →* (H →L[ℂ] H)) (hn : ∀ y x, ‖ρ y x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun y => ρ y x)
  (K : OpenSubgroup B) (hK : IsCompact (K : Set B))
  {F : ℕ → G → ℂ} {c : ℝ} (h : IsScaledPowerFamily μ F c)

local notation "π" => ρ.comp q.arch
local notation "hnA" => (fun a => hn (q.arch a))
local notation "hmA" => (fun x => ((hc x).comp q.continuous_arch).aestronglyMeasurable (μ := μ))
local notation "σ" => ρ.comp q.finite
local notation "hnB" => (fun b => hn (q.finite b))
local notation "hmB" => (fun x => ((hc x).comp q.continuous_finite).aestronglyMeasurable (μ := ν))
local notation "Y" => finiteAction ν σ hnB hmB
local notation "P" => Y (HeckeAlgebra.normalizedIndicator ν K hK)
local notation "U" => h.integrated π hnA hmA

/-- Average at the finite level times the given normalized archimedean power. -/
def levelAction (j : ℕ) : H →L[ℂ] H := P * U j

local notation "V" => q.levelAction μ ν ρ hn hc K hK h

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace B] in
private theorem level_commute (a : G) : Commute P ((π) a) :=
  finiteAction_commute ν σ hnB hmB _ _ fun b => (q.commute b a).map ρ

theorem levelAction_mul (i j : ℕ) : V i * V j = (c : ℂ) • V (i + j + 1) := by
  have hp : Commute P (U i) := commute_integratedIsometricAction μ π hnA hmA _ _ P
    (q.level_commute ν ρ hn hc K hK)
  unfold levelAction
  rw [← mul_assoc, mul_assoc P _ P, ← hp.eq, ← mul_assoc, finiteAction_idempotent,
    mul_assoc, h.integrated_mul, mul_smul_comm]

theorem levelAction_traceClass (hs : IsHilbertSchmidt (V 0)) : IsTraceClass (V 1) := by
  have ht : IsTraceClass (V 0 * V 0) := hilbertSchmidtProductTraceClass H H _ _ hs hs
  rw [q.levelAction_mul] at ht
  simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr h.1.ne')] using
    isTraceClass_smul (c : ℂ)⁻¹ _ ht

variable [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
  [SecondCountableTopology E] [LocallyCompactSpace E] (η : Measure E) [IsHaarMeasure η]
local notation "d" => (q.scale μ ν η : ℂ)

/-- A scalar in the global trace normalization can be absorbed entirely into the
finite test operator. The archimedean powers are unchanged. -/
theorem normalized_product (z : ℂ) (j : ℕ) (g : HeckeAlgebra ν) (k : E → ℂ) (hk : Continuous k)
    (he : ∀ a b, k (q.hom (a,b)) = F j a * g b)
    (T : H →L[ℂ] H) (ht : ∀ x, T x = z • ∫ y, k y • ρ y x ∂η) :
    ((z / d) • Y g) * U j = T := by
  have hd := Complex.ofReal_ne_zero.mpr (q.scale_pos μ ν η).ne'
  rw [smul_mul_assoc]
  ext1 x
  rw [_root_.smul_apply, ht]
  have heq := q.product_integral μ ν η ρ hn hc _ (h.integrable j) g
    (HarmonicAnalysis.SchwartzBruhat.integrable (HeckeAlgebra.toTestFunction ν g) ν) k hk he x
  change (z / d) • (∫ b, g b • ρ (q.finite b) (∫ a, F j a • ρ (q.arch a) x ∂μ) ∂ν) = _
  rw [heq, smul_smul, div_mul_cancel₀ _ hd]

include h in
theorem integral_traceClass (ht : IsTraceClass (V 1)) (z : ℂ) (j : ℕ) (g : HeckeAlgebra ν)
    (hg : ∀ b : K, ∀ y, g (y * b) = g y) (k : E → ℂ) (hk : Continuous k)
    (he : ∀ a b, k (q.hom (a,b)) = F (2*j+1) a * g b)
    (T : H →L[ℂ] H) (hT : ∀ x, T x = z • ∫ y, k y • ρ y x ∂η) : IsTraceClass T := by
  let A := (z / d) • Y g
  have ha : A * P = A := by
    rw [show A = _ from rfl, smul_mul_assoc, finiteAction_rightInvariant ν σ hnB hmB K hK g hg]
  rw [← q.normalized_product μ ν ρ hn hc h η z _ g k hk he T hT,
    ← h.levelOperator_moment π hnA hmA P (q.level_commute ν ρ hn hc K hK) A ha j,
    pow_succ, ← mul_assoc]
  exact isTraceClass_postcomp _ _ (h.levelOperator_traceClass π hnA hmA P ht)

variable [IsInvInvariant μ] [IsInvInvariant ν] {I X : Type*} {L : I → X → ℂ}

/-- Transfer the spectral moment reduction to the global operators with their own
normalization and summand trace factors. -/
theorem integralMoments (ht : IsTraceClass (V 1)) (W : I → Submodule ℂ H)
    [∀ i, CompleteSpace (W i)] (hw : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hρ : ∀ i y v, v ∈ W i → ρ y v ∈ W i) (z : ℂ) (g : X → HeckeAlgebra ν)
    (hg : ∀ x, ∀ b : K, ∀ y, g x (y * b) = g x y)
    (k : X → ℕ → E → ℂ) (hk : ∀ x j, Continuous (k x j))
    (he : ∀ x j a b, k x j (q.hom (a,b)) = F (2*j+1) a * g x b)
    (T : X → ℕ → H →L[ℂ] H) (hT : ∀ x j v, T x j v = z • ∫ y, k x j y • ρ y v ∂η)
    (hl : ∀ i, ∃ C : ℕ → ℂ, ∀ x j,
      operatorTrace (summandCompression (W i) (T x j)) = L i x * C j) :
    HasSpectralMoments H L (fun x j => operatorTrace (T x j)) := by
  let A (x : X) := (z / d) • Y (g x)
  have ha (x : X) : A x * P = A x := by
    dsimp only [A]
    rw [smul_mul_assoc, finiteAction_rightInvariant ν σ hnB hmB K hK _ (hg x)]
  have hm (x : X) (j : ℕ) : A x * U (2*j+1) = T x j :=
    q.normalized_product μ ν ρ hn hc h η z _ _ _ (hk x j) (he x j) _ (hT x j)
  have hfac (i : I) : ∃ C : ℕ → ℂ, ∀ x j,
      operatorTrace (summandCompression (W i) (A x * U (2*j+1))) = L i x * C j := by
    simp_rw [hm]
    exact hl i
  have hs := h.spectralMoments π hnA hmA P (finiteAction_symmetric ν σ hnB hmB K hK)
    (q.level_commute ν ρ hn hc K hK) ht W hw (fun i a => hρ i (q.arch a))
    (fun i => finiteAction_mapsTo ν σ hnB hmB _ _ (fun b => hρ i (q.finite b))) A ha hfac
  simp_rw [hm] at hs
  exact hs

end Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
