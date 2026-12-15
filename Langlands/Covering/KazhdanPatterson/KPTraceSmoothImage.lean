import Langlands.Covering.KazhdanPatterson.KPTraceLevelIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceLevelGrowth
import Langlands.Analysis.NormalizedAverageApproximation

/-! # Smooth representatives at finite level on the covering spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
open private pullback_locallyIntegrable from Langlands.Covering.KazhdanPatterson.KPTraceCoverGrowth
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem pointwise_integral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [T2Space (LeftQuotient H)] [LocallyCompactSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)) [IsFiniteMeasure ν] [ν.Regular]
    (hr : ∀ a, MeasurePreserving (rightTranslate H a) ν ν)
    (dg : Measure G) [dg.IsHaarMeasure] (k : G → ℂ) (hi : Integrable k dg)
    (v : Lp ℂ 2 ν) (f : LeftQuotient H → ℂ)
    (hf : ∀ x, f (LeftCosetSpace.mk H x) = ∫ a, k a * v (LeftCosetSpace.mk H (x * a)) ∂dg) :
    ((∫ a, k a • quotientRightRegular H ν hr a v ∂dg : Lp ℂ 2 ν) : LeftQuotient H → ℂ) =ᵐ[ν] f := by
  let act (x : LeftQuotient H) (a : G) := rightTranslate H a x
  have hact : Continuous (fun z : LeftQuotient H × G => act z.1 z.2) :=
    (continuous_rightTranslate_uncurry H).comp continuous_swap
  have hh := integratedTranslationPointwise _ ν G dg act hact.measurable
    hr (quotientRightRegular H ν hr) (norm_quotientRightRegular_apply H ν hr)
    (aestronglyMeasurable_quotientRightRegular_apply H ν hr dg)
    (quotientRightRegular_coeFn H ν hr) k hi v
  exact hh.2.trans (Eventually.of_forall fun a => by
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective H a
    exact (hf x).symm)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin (r+1))).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

/-- Smoothness on the quotient with one polynomial growth degree for all
archimedean enveloping derivatives of the pullback. -/
def TraceSmooth (m : ℕ) :
    letI := C.topology
    letI := C.datum.adelicTopology
    (Q → ℂ) → Prop := by
  let := C.topology
  let := C.datum.adelicTopology
  exact fun f => Continuous f ∧ ∃ hf : IsSmoothFunction π (f ∘ q),
    ∀ D : AdelicEnvelopingAlgebra K S hs, ∃ b : ℝ, 0 ≤ b ∧ ∀ x : E,
      ‖coverEnvelopingValue hc hf D x‖ ≤ b * adelicHeight K S ρ (π x) ^ m

/-- The degree is common to all test functions and all quotient vectors. -/
theorem exists_traceSmooth :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      ν ≠ 0 → ∃ m : ℕ, ∀ k : E → ℂ, IsCoverTestFunction π k → ∀ v : Lp ℂ 2 ν,
        ∃ f : Q → ℂ, C.TraceSmooth m f ∧
          (kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν k v : Q → ℂ) =ᵐ[ν] f := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro ν hν hfin hne
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : BorelSpace Q := ⟨rfl⟩
  let := cov.t2Space
  let := cov.locallyCompactSpace
  let := cov.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure cov
  let := adelicHaarUnimodularity.2 K S (isConnectedReductive_generalLinear K (Fin (r+1)))
  let := isMulRightInvariant_of_openMap_compact_ker π
    cov.isCoveringMap.continuous cov.isCoveringMap.isOpenMap cov.finite_ker.isCompact
    (coverHaarMeasure cov) Measure.haar
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  obtain ⟨hΔ, hcent⟩ := kpTrace_automorphic_topology C.datum C.levels C.proj C.rationalLift hσ
    (Nat.succ_ne_zero r) hA
  let : LocallyCompactSpace Δ := hΔ.locallyCompactSpace
  let : SecondCountableTopology Δ := TopologicalSpace.Subtype.secondCountableTopology (Δ : Set E)
  obtain ⟨vol, hvol, hright, hcompat⟩ := kpTrace_compatible_of_open_center Δ hΔ hcent
    (coverHaarMeasure cov) ν hne hν
  let := leftQuotient_t2Space Δ hΔ
  let := leftQuotient_locallyCompactSpace Δ
  let := hcompat.regular
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (S).X.left)
    infer_instance
  have hm := kpTrace_automorphic_mass C.datum C.levels C.proj C.rationalLift hσ
    (Nat.succ_ne_zero r) hA ρ (Nat.succ_pos r) hρ vol
  obtain ⟨m, hg⟩ := quotientCoverSmoothing_growth cov Δ hΔ vol hcompat _
    (fun x => one_le_adelicHeight K S ρ (Nat.succ_pos r) (π x)) hm
  refine ⟨m, fun k hk v => ?_⟩
  obtain ⟨_, hsm, hd⟩ := coverRightConvolutionDifferentiation _ hs hc cov hk
    (pullback_locallyIntegrable cov Δ hΔ vol hcompat v)
  let F := quotientCoverSmoothing cov Δ k v
  have hinv (a : Δ) (x : E) : F (a.val * x) = F x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun b => by
      simp only [Function.comp_apply, mul_assoc, LeftCosetSpace.mk_subgroup_mul]
  refine ⟨LeftCosetSpace.lift Δ F hinv, ⟨LeftCosetSpace.continuous_lift Δ F hinv hsm.1,
    hsm, fun D => ?_⟩, ?_⟩
  · obtain ⟨b,hb,hbound⟩ := hg _ (coverConvolutionKernelDerivative_testFunction _ hs hc cov hk D).1 v
    refine ⟨b,hb,fun x => ?_⟩
    change ‖coverEnvelopingValue hc hsm D x‖ ≤ _
    rw [hd]
    exact hbound x
  · exact pointwise_integral Δ ν hcompat.right_invariant (coverHaarMeasure cov) k
      (hk.1.1.integrable_of_hasCompactSupport hk.2.1) v _ (fun x => rfl)

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
local notation "s" => C.traceInfiniteMap hr h1
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- It suffices to bound smooth representatives lying in the given label space. -/
theorem traceLevelGrowth_of_smoothBounds (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      (∀ N : ℕ, ∃ g : ℕ → Q → ℝ, (∀ i, Continuous (g i) ∧ Integrable (fun x => g i x ^ 2) ν) ∧
        ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
          (z : Q → ℂ) =ᵐ[ν] f → ∃ (i : ℕ) (b : ℝ), ∀ x, ‖f x‖ ≤ b * ‖g i x‖) →
      C.traceLevelGrowth hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let : ∀ v, TopologicalSpace ((σ v).Extension) := fun v => (D v).topology
  intro ν hν hfin B d t hne hb L _ φ
  obtain ⟨N,hN⟩ := C.exists_traceSmooth ν hν hne
  obtain ⟨g,hg,hg'⟩ := hb N
  obtain ⟨k,hk,a,_,ha⟩ := C.exists_traceLevelIntegral hr h1 V D m hv ν hν L φ
  refine ⟨g,hg,fun z hz hfix => ?_⟩
  obtain ⟨f,hf,he⟩ := hN k hk ((a : ℂ) • z)
  rw [← ha z hfix] at he
  refine ⟨f,hf.1,he,hg' _ ?_ f hf he⟩
  by_cases hi : Integrable (fun y => φ.val.val y • kpL2RightAction ν hν (s y) z) m
  · exact NormalizedAverage.integral_mem_of_isClosed _ (Submodule.isClosed_topologicalClosure _) hi
      (fun y => (kpLabelSpace hν C.ε.val B d t).smul_mem _
        (kpLabelSpace_invariant hν C.ε.val B d t _ _ hz))
  · rw [integral_undef hi]
    exact Submodule.zero_mem _

end Langlands.KazhdanPatterson.KPTraceCoverData
