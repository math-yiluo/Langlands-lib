import Langlands.Covering.KazhdanPatterson.KPArchPlaceFactors
import Langlands.Covering.KazhdanPatterson.KPLinearCutoffLimit
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction
import Langlands.Covering.KazhdanPatterson.KPGenuineArchKernel
import Langlands.Covering.KazhdanPatterson.KPRankTwoGenuineLevelTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoFixedLevelTraceClass

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option Elab.async false

open AlgebraicGeometry MeasureTheory

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Unramified
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution
open scoped ContDiff

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open RankTwoMoments

attribute [local instance] closureComplete LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
open ArchimedeanUnitary ArchimedeanGL
open scoped Classical

open scoped _root_.Topology

/-- Truncated comparison on product tests with common complementary bump and
cancelling spectral masses at a single infinite place. -/
def KPRankTwoPlaceComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n],
    Even n → ∀ (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  ∀ (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm),
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → ∀ [IsFiniteMeasure ν],
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V →
  ∃ hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ).Extension
  ∀ (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ))),
  letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (D v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  haveI : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology _ (D v)
  let L := fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion
  haveI : ∀ v, T2Space (L v) := fun _ => LocalFieldTopology.generalLinear_t2Space _ 2
  haveI : ∀ v, LocallyCompactSpace (L v) := fun _ => LocalFieldTopology.generalLinear_locallyCompactSpace _ 2
  haveI : ∀ v, TotallyDisconnectedSpace (L v) := fun _ => LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ 2
  letI : ∀ v, MeasurableSpace (L v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (L v) := fun _ => ⟨rfl⟩
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)],
  let j := fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 C.hc C.ρ C.hJ C.s C.hs
  let Words := List ({v // v ∉ V} × ℕ × ℤ)
  ∃ (m : ∀ v, Measure (L v)) (hm : ∀ v, IsHaarMeasure (m v)),
  letI : MeasurableSpace (InfiniteAdelicGL K 2) := borel _
  haveI : BorelSpace (InfiniteAdelicGL K 2) := ⟨rfl⟩
  letI := C.datum.adelicTopology
  letI := C.group
  letI := C.datum.adelic_isTopologicalGroup C.levels
  let A := kpPureArchimedeanSubgroup C.datum
  letI : MeasurableSpace A := borel _
  haveI : BorelSpace A := ⟨rfl⟩
  ∃ (μ₀ : Measure (InfiniteAdelicGL K 2)) (hμ₀ : IsHaarMeasure μ₀)
    (μ₁ : Measure A) (_ : IsHaarMeasure μ₁),
  ∃ (𝕜 : Type) (_ : RCLike 𝕜) (W : ArchimedeanPlaceModel K 𝕜),
  let U := Matrix.unitaryGroup (Fin 2) 𝕜
  letI : MeasurableSpace U := borel _
  haveI : BorelSpace U := ⟨rfl⟩
  ∃ (ρ : Measure U) (_ : IsProbabilityMeasure ρ),
  let F := KPArchRadial.placeMass W μ₀ ρ
  ∀ p : KPSplitPair K,
  let t := p.tests K (KPArchRadial.factors W)
  F t.1 + p.coeff * F t.2 = 0 →
  ∃ (ψ : A → ℂ) (hψ : Integrable ψ μ₁),
    let B := C.genuineArchKernel hν μ₁ ψ hψ
    let j' := fun w : {v // v ∉ V} => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
    let hc := fun v : V => C.continuous_twisted_orbit v.val (D v) ν hν (by infer_instance)
    let GLG := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
    let P := kpSignedAmbientTest K 1 V e he m μ₀ t.1 t.2 p.coeff
    KPGenuineLevelTraceClass hν C.ε.val j' (C.outsideLevel V hv) j B ∧
    ∀ (f : ∀ v, SchwartzBruhat (L v)) (ft : ∀ v, SchwartzBruhat (G v)),
        (∀ v : V, IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property).val (ft v) ∧
        ∀ x : L v, JacquetLanglands.IsRegularSemisimple (x ^ n) →
          KPHeckeIntegralIdentity (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ) (f v) (ft v) x
            (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v.1)
              (WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v.1 0 C.hc C.ρ)
              (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) 0 x)) →
    ∃ (r : ℕ → ℝ) (Y : ℕ → Set (KPAutomorphicQuotient C.datum C.rationalLift))
      (Z : ℕ → Set (CanonicalQuotient K GLG)) (hY : ∀ i, MeasurableSet (Y i)) (hZ : ∀ i, MeasurableSet (Z i))
      (H J : ℕ → Words → ℂ),
      Tendsto r atTop atTop ∧ Tendsto (fun i => ν (Y i)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun i => canonicalMeasure K GLG (Z i)ᶜ) atTop (𝓝 0) ∧
      LineAsymptotic atTop r H ∧ LineAsymptotic atTop r J ∧
      ∀ w : Words, ∃ d : ℂ, Tendsto (fun i =>
        (C.genuineCutoffTrace V hv hν μ j hc B ft w (hY i) + H i w) -
        (ordinaryCutoffTrace (K := K) (ordinaryWordOperator (K := K) V w * P f) (hZ i) + J i w) -
        (r i : ℂ) * d) atTop (𝓝 0)

/-- Single-place truncated comparison suffices for the operator identity under ordinary
trace class at compact open level. -/
theorem kpRankTwoOperatorComparison_of_place (h : KPRankTwoPlaceComparisonStatement)
    (ht : KPRankTwoFixedLevelTraceClassStatement) : KPRankTwoOperatorComparisonStatement := by
  intro K _ _ _ n _ heven hζ C e he heK ν hν hn hf S hspl hsph hmet t htS
  let := C.topology
  obtain ⟨V₁, h₁⟩ := h K n heven hζ C e he heK ν hν hn
  obtain ⟨V₂, h₂⟩ := kpLinearSphericalProjection_eventually_ne_zero S hspl hsph
  refine ⟨V₁ ∪ V₂, ?_⟩
  intro V hV _
  obtain ⟨hv, hv'⟩ := h₁ V (Finset.subset_union_left.trans hV)
  have hne := h₂ V (Finset.subset_union_right.trans hV)
  refine ⟨hv, ?_⟩
  intro G W _ _ τ D hτ hcomp L μ hμ j Words
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology _ (D v)
  let : ∀ v, MeasurableSpace (L v) := fun _ => borel _
  have : ∀ v, BorelSpace (L v) := fun _ => ⟨rfl⟩
  obtain ⟨m, hm, hk⟩ := hv' D μ
  let : MeasurableSpace (InfiniteAdelicGL K 2) := borel _
  have : BorelSpace (InfiniteAdelicGL K 2) := ⟨rfl⟩
  let := C.datum.adelicTopology
  have := C.group
  have := C.datum.adelic_isTopologicalGroup C.levels
  let A := kpPureArchimedeanSubgroup C.datum
  let : MeasurableSpace A := borel _
  have : BorelSpace A := ⟨rfl⟩
  obtain ⟨μ₀, hμ₀, μ₁, _, 𝕜, inst, w, hk⟩ := hk
  let U := Matrix.unitaryGroup (Fin 2) 𝕜
  let : MeasurableSpace U := borel _
  have : BorelSpace U := ⟨rfl⟩
  obtain ⟨ρ, hρ, hk⟩ := hk
  obtain ⟨p, ha, hφ⟩ := exists_kpSplitSignedOrdinaryTrace K V e he μ₀ (KPArchRadial.factors w)
    S hspl ht hne (KPArchRadial.placeMass w μ₀ ρ) (KPArchRadial.placeMass_unbounded w μ₀ ρ) m
  obtain ⟨ψ, hψ, hB, heq⟩ := hk p ha
  let φ := (p.tests K (KPArchRadial.factors w)).1
  let χ := (p.tests K (KPArchRadial.factors w)).2
  let a := p.coeff
  let B := C.genuineArchKernel hν μ₁ ψ hψ
  let hc := fun v : V => C.continuous_twisted_orbit v.val (D v) ν hν hf
  have hi : ∀ p q, p ≠ q → ∀ g h, Commute (j p g) (j q h) := by
    intro p q hpq g h
    exact kpFinitePlaceAdelicEmbedding_commute (hJ := C.hJ) (hs := C.hs) (fun h => hpq (Subtype.ext h))
      (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 C.hc C.ρ g) (kpFinitePlaceTwistedCoverEquiv hζ q.val 0 C.hc C.ρ h)
  let j' := fun w : {v // v ∉ V} => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
  have ho : ∀ p g w b, Commute (j p g) (j' w b) := by
    intro p g w b
    exact kpFinitePlaceAdelicEmbedding_commute (hJ := C.hJ) (hs := C.hs)
      (fun h : p.val = w.val => w.property (h ▸ p.property))
      (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 C.hc C.ρ g) (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ b)
  have hcomm := fun (p : V) g => C.genuineArchKernel_comm hν μ₁ ψ hψ p.val g
  refine ⟨m, hm, C.genuineLevelTrace V hv hν μ j hc B, _,
    C.isGenuineTrace_genuineLevelTrace V hv hν μ j hc B hi ho hcomm hB, hφ, ?_⟩
  intro f ft hmatch
  obtain ⟨r, Y, Z, hY, hZ, H, J, hr, hy, hz, hH, hJ, hdiff⟩ := heq f ft hmatch
  let P := kpSignedAmbientTest K 1 V e he m μ₀ φ χ a f
  have hp : IsTraceClass (ordinaryDiscrete (K := K) P) := by
    have hd (θ : SmoothCompactKernel K 2) := kpAmbientTest_discrete_traceClass K V e he m μ₀ ht θ f
    have hadd := isTraceClass_add _ _ (hd φ) (isTraceClass_smul a _ (hd χ))
    convert hadd using 1
    apply ContinuousLinearMap.ext
    intro x
    simp only [P, kpSignedAmbientTest, ordinaryDiscrete, ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.smul_apply, map_add, map_smul]
  exact compare_of_cutoff hr
    (fun w => C.genuineCutoffTrace_tendsto V hv hν μ j hc B hi ho hcomm hB ft w hY hy)
    (fun w => ordinaryCutoffTrace_tendsto (K := K) _
      (discrete_word_traceClass (K := K) (V := V) P hp w) hZ hz) hH hJ hdiff

end Langlands.KazhdanPatterson
