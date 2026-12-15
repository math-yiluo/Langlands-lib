import Langlands.Analysis.HilbertSchmidtCountableBounds
import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSmoothing

/-! # Growth on the automorphic quotient and smoothing at a joint finite level -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.HarmonicAnalysis
open Langlands.UnitaryOccurrence
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

section
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X : Type} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X} [ν.IsOpenPosMeasure]
  [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]

private theorem growth_on_subspace (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure]
    (σ : InfiniteAdelicGL K r →* (E →L[ℂ] E)) (hσ : IsUnitaryRepresentation σ)
    (φ : SmoothCompactKernel K r) (J : E →L[ℂ] Lp ℂ 2 ν) (hJ : ∀ x, ‖J x‖ = ‖x‖)
    (g : ℕ → X → ℝ) (hg : ∀ n, Continuous (g n) ∧ Integrable (fun x => g n x ^ 2) ν)
    (h : ∀ z, ∃ f : X → ℂ, Continuous f ∧
      ((∫ a, φ.val.val a • J (σ a z) ∂m : Lp ℂ 2 ν) : X → ℂ) =ᵐ[ν] f ∧
      ∃ (n : ℕ) (C : ℝ), ∀ x, ‖f x‖ ≤ C * ‖g n x‖) :
    IsHilbertSchmidt (integratedKernel m σ hσ φ) := by
  have hn : ∀ a x, ‖σ a x‖ = ‖x‖ := fun a =>
    (LinearMap.norm_map_iff_inner_map_map (σ a)).mpr (hσ.2 a)
  have hm : ∀ x, AEStronglyMeasurable (fun a => σ a x) m := by
    let : SecondCountableTopology (InfiniteAdelicGL K r) := infiniteGL_secondCountableTopology K r
    exact fun x => (hσ.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hφ : Integrable φ.val.val m :=
    (ArchimedeanGL.continuous K r φ.val).integrable_of_hasCompactSupport φ.property
  have ht : HasCountableL2Bounds (J ∘L integratedKernel m σ hσ φ) := by
    apply hasCountableL2Bounds_of_growth _ g hg
    intro z
    rw [ContinuousLinearMap.comp_apply, integratedKernel_isIntegratedOperator m σ hσ φ,
      ← J.integral_comp_comm (isometricActionIntegrand_integrable m σ hn hm _ hφ z)]
    simp only [map_smul]
    exact h z
  obtain ⟨s, b, hb⟩ := ht.isHilbertSchmidt
  exact ⟨s, b, by simpa only [ContinuousLinearMap.comp_apply, hJ] using hb⟩

end
namespace KPTraceCoverData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))

local notation "U" => kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
local notation "ι" => (fun v : V => C.traceFiniteInclusion v.val)
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "j" => C.traceFiniteMap
local notation "jInf" => C.traceInfiniteMap hr h1

variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- Individual growth bounds for archimedean convolutions of vectors of a given
label invariant under the finite joint level. -/
def traceLevelGrowth :
    letI := C.topology
    ∀ (ν : Measure Q) (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (_B : Set (Submodule ℂ (Lp ℂ 2 ν))) (_d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (_t : ℝ), Prop := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro ν hν hfin B d t
  let π := kpL2RightAction ν hν
  exact ∀ L : ∀ v, OpenSubgroup (G v), (∀ v, IsCompact (L v : Set (G v))) →
    ∀ φ : SmoothCompactKernel K (r+1), ∃ g : ℕ → Q → ℝ,
      (∀ n, Continuous (g n) ∧ Integrable (fun x => g n x ^ 2) ν) ∧
      ∀ z ∈ kpLabelSpace hν C.ε.val B d t,
        (∀ b ∈ kpJointLevel ι U (fun v => (L v).toSubgroup), π (j b) z = z) →
        ∃ f : Q → ℂ, Continuous f ∧
          ((∫ a, φ.val.val a • π (jInf a) z ∂m : Lp ℂ 2 ν) : Q → ℂ) =ᵐ[ν] f ∧
          ∃ (n : ℕ) (c : ℝ), ∀ x, ‖f x‖ ≤ c * ‖g n x‖

theorem traceLevelSmoothing_of_growth :
    letI := C.topology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
    C.traceLevelGrowth hr h1 V D m ν hν B d t → C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro ν hν hfin B d t hne hg L hL P φ
  let : ν.IsOpenPosMeasure := kpTrace_openPosMeasure C.datum C.levels C.proj C.rationalLift hν hne
  obtain ⟨g, hc, h⟩ := hg L hL φ
  let M := kpLabelSpace hν C.ε.val B d t
  let R := kpLabelAction hν C.ε.val B d t
  let W := fixedSpace (R.comp j) P
  refine growth_on_subspace m _ _ φ (M.subtypeL ∘L W.subtypeL) (fun _ => rfl) g hc ?_
  intro z
  exact h z.val.val z.val.property fun b hb => congrArg Subtype.val (mem_fixedSpace.mp z.property b hb)

end KPTraceCoverData
end Langlands.KazhdanPatterson
