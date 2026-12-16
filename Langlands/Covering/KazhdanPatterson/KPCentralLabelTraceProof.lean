import Langlands.Covering.KazhdanPatterson.KPCentralLabelTraceStatement
import Langlands.Covering.KazhdanPatterson.KPChamberIdealBoundProof
import Langlands.Covering.KazhdanPatterson.KPLabelChamberEvaluationProof
import Langlands.Covering.KazhdanPatterson.KPLabelManifoldTestProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.Automorphic Langlands.Archimedean Langlands.UnitaryOccurrence
open Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace
open Langlands.Analysis.OperatorIdeals
open scoped Manifold ContDiff
attribute [local irreducible] IsTraceClass leftModulus operatorTrace

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K 2
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin 2)).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "cov" => isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
local notation "Zs" => AdelicEnvelopingCenter K S hs
private local instance (m : ℕ) : LocallyOfFiniteType (kpLinearScheme K m).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin m)).smooth
  inferInstance

/-- On one label it suffices to find a cofinite central annihilator for a
single smooth representative with nonzero pullback. -/
private theorem label_ideal :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      C.TraceCentralLabels ν hν B d →
    ∃ J : Ideal Zs, Module.Finite ℂ (Zs ⧸ J.restrictScalars ℂ) ∧
      ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ (f : Q → ℂ) (hf : IsSmoothFunction π (f ∘ q)),
        (z : Q → ℂ) =ᵐ[ν] f → ∀ Z ∈ J, coverEnvelopingValue hc hf Z.val = 0 := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro ν hν hfin B d t hne hl
  obtain ⟨horb,a,ha⟩ := hl
  let : BorelSpace Q := ⟨rfl⟩
  let : ν.IsOpenPosMeasure := kpTrace_openPosMeasure C.datum C.levels C.proj C.rationalLift hν hne
  have hle : kpLabelSpace hν C.ε.val B d t ≤ quotientCentralEigenspace cov hs hc Δ ν hν horb (a t) := by
    refine Submodule.topologicalClosure_minimal _ (sSup_le fun X hX => ?_)
      (isClosed_quotientCentralEigenspace _ _ _ _ _ _ _ _)
    rw [← hX.2.2]
    exact ha X hX.1 hX.2.1
  have hev : ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ (f : Q → ℂ) (hf : IsSmoothFunction π (f ∘ q)),
      (z : Q → ℂ) =ᵐ[ν] f → ∀ Z : Zs, coverEnvelopingValue hc hf Z.val = a t Z • (f ∘ q) := by
    intro z hz f hf he Z
    exact coverEnvelopingValue_of_quotientCentralEigenspace cov hs hc Δ ν hν horb
      (isConnectedReductive_generalLinear K (Fin 2)) (a t) z (hle hz) f hf he Z
  by_cases h : ∃ z ∈ kpLabelSpace hν C.ε.val B d t, ∃ f : Q → ℂ,
      IsSmoothFunction π (f ∘ q) ∧ (z : Q → ℂ) =ᵐ[ν] f ∧ f ∘ q ≠ 0
  · obtain ⟨z, hz, f, hf, he, hne'⟩ := h
    have hfinite : Langlands.Covering.CentralCover.IsCenterFinite hs hc π (f ∘ q) := by
      apply isCenterFinite_of_finiteDimensional_span_coverEnvelopingValue hc cov hf
      refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f ∘ q})
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨Z, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨a t Z, (hev z hz f hf he Z).symm⟩
    obtain ⟨J, hJ, hAnn⟩ := hfinite
    refine ⟨J, hJ, ?_⟩
    intro w hw g hg he' Z hZ
    have h0 : a t Z • (f ∘ q) = 0 := by
      rw [← hev z hz f hf he Z]
      funext x
      obtain ⟨u, hu⟩ := hf.2.1 x
      rw [coverEnvelopingValue_of_slice hc cov hf Z.val hu]
      exact hAnn Z hZ x u hu
    rw [hev w hw g hg he' Z, (smul_eq_zero.mp h0).resolve_right hne', zero_smul]
  · refine ⟨⊤, ?_, ?_⟩
    · change Module.Finite ℂ (Zs ⧸ (⊤ : Submodule ℂ Zs))
      infer_instance
    intro z hz f hf he Z _
    have h0 : f ∘ q = 0 := Classical.byContradiction fun hne' => h ⟨z, hz, f, hf, he, hne'⟩
    rw [hev z hz f hf he Z, h0, smul_zero]

end

set_option backward.isDefEq.respectTransparency true in
private theorem label_bound {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    let Q := KPAutomorphicQuotient C.datum C.rationalLift
    ∃ H : C.TraceChamber,
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      C.TraceCentralLabels ν hν B d →
    ∃ g : Q → ℝ, ((∀ x, 1 ≤ ‖g x‖) ∧ Continuous g ∧ Integrable (fun x => g x ^ 2) ν) ∧
      ∀ N : ℕ, ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
        (z : Q → ℂ) =ᵐ[ν] f → ∃ c : ℝ, ∀ x, ‖H.mainTerm f x‖ ≤ c * ‖g x‖ := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro Q
  obtain ⟨H, hbound⟩ := kpChamberIdealBound K n hζ 0 C
  refine ⟨H, ?_⟩
  intro ν hν _ B d a hne hl
  obtain ⟨J, hJ, hAnn⟩ := label_ideal C ν hν B d a hne hl
  obtain ⟨g, hg, hig, hg₁, hmain⟩ := hbound ν hν J hJ
  refine ⟨g, ⟨fun x => (hg₁ x).trans (le_abs_self _), hg, hig⟩, ?_⟩
  intro N z hz f hf he
  obtain ⟨c, hc', hle⟩ := hmain f ((Lp.memLp z).ae_eq he) ⟨N, hf⟩ hf.2.choose
    (hAnn z hz f hf.2.choose he)
  exact ⟨c, fun x => (hle x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc')⟩

set_option backward.isDefEq.respectTransparency true in
theorem kpCentralLabelTrace : KPCentralLabelTraceStatement := by
  intro K _ _ n _ hζ C Γ
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  obtain ⟨H, hbound⟩ := label_bound C
  obtain ⟨E, e₁, e₂, e₃, e₄, hLie, hev⟩ := kpLabelChamberEvaluation K n hζ C
  refine ⟨E, e₁, e₂, e₃, e₄, hLie, ?_⟩
  intro V hv ν hν _ hne Ω B d a hl B' R π U ι τ D G _ _ _ _ _ _ μ _ hn hc σ hσ _ _ m _ t A
  let : ∀ v, TopologicalSpace (τ v).Extension := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (τ v).Extension := fun v => (D v).isTopologicalGroup
  refine kpLabelManifoldTest K n hζ C V hv ν hν Ω B d a μ hn hc hσ E E 𝓘(ℝ, E) m t ?_
  intro L _
  refine hev V hv ν hν hne B' d a D hσ m t L H ?_
  obtain ⟨horb, b, hb⟩ := hl
  obtain ⟨g, hg, hmain⟩ := hbound ν hν B' d a hne ⟨horb, b, fun X hX => hb X hX.1⟩
  intro N
  refine ⟨fun _ => g, fun _ => hg, ?_⟩
  intro z hz _ f hf he
  exact ⟨0, hmain N z hz f hf he⟩

end Langlands.KazhdanPatterson
