import Langlands.Covering.KazhdanPatterson.KPJointNormalizedComparison
import Langlands.Covering.KazhdanPatterson.KPArchSignedTransfer
import Langlands.Covering.KazhdanPatterson.KPRankTwoPlaceComparison
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryMomentsProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoTamePowerActionProof

/-! # From the signed comparison to automorphic mixed moments -/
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
open KPArchRadial

/-- For a fixed tame complement, choose the ordinary measures and one infinite
place before testing the signed cancellation condition. A genuine trace for
each such pair must compare on all matching tests with one common scale. -/
def KPTraceCoverData.HasSignedTraceComparison
    {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
    (e : ∀ v : HeightOneSpectrum (𝓞 K), FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    {ν : letI := C.topology; Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : letI := C.topology; IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    [hfin : letI := C.topology; IsFiniteMeasure ν]
    (V : Finset (HeightOneSpectrum (𝓞 K)))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) : Prop :=
  letI := C.topology
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ).Extension
  ∀ (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ))),
  (∀ v : V, @IsHomeomorph _ _ _ (D v).topology
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 0 C.hc C.ρ C.hJ C.s C.hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ v.1 0 C.hc C.ρ).symm)) →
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
  ∃ (μ₀ : Measure (InfiniteAdelicGL K 2)) (hμ₀ : IsHaarMeasure μ₀),
  ∃ (𝕜 : Type) (_ : RCLike 𝕜) (W : ArchimedeanPlaceModel K 𝕜),
  let U := Matrix.unitaryGroup (Fin 2) 𝕜
  letI : MeasurableSpace U := borel _
  haveI : BorelSpace U := ⟨rfl⟩
  let F := KPArchRadial.placeMass W μ₀ (unitaryLaw W)
  ∀ p : KPSplitPair K,
  let t := p.tests K (KPArchRadial.factors W)
  F t.1 + p.coeff * F t.2 = 0 →
  ∃ T : (∀ v, SchwartzBruhat (G v)) → Words → ℂ,
    C.IsGenuineTrace V hv hν μ j T ∧ HasNormalizedComparison V
      (fun (f : ∀ v, SchwartzBruhat (L v)) (ft : ∀ v, SchwartzBruhat (G v)) =>
        ∀ v : V, IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property).val (ft v) ∧
          KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v.val)
            (WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v.val 0 C.hc C.ρ)
            (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val) 0 (f v) (ft v))
      T (kpSignedOrdinaryTrace K V e he μ₀ t.1 t.2 p.coeff m)

/-- The signed comparison need only be given at nonempty finite sets containing
all bad places. The detecting choice of the signed pair is made after the
ordinary and covering finite measures are fixed. -/
theorem kpRankTwoSelbergMoments_of_signed (hfix : KPRankTwoFixedLevelTraceClassStatement)
    (H :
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
      ∀ (V : Finset (HeightOneSpectrum (𝓞 K)))
        (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
        V.Nonempty → C.HasSignedTraceComparison e he hν V hv) :
    KPRankTwoSelbergMomentsStatement := by
  classical
  intro K _ _ _ n _ heven hζ hc ρ J hJ s hs hcoeff hTor top group hopen hloc ε hε e he heK
    ν hν hn hf S hspl hsph hmet t ht
  let C : KPTraceCoverData hζ 2 0 :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, top, group, hopen, hloc, ⟨ε, hε⟩⟩
  have htame : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite,
      (Sum.inl p : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n :=
    Sum.inl_injective.tendsto_cofinite.eventually (eventually_kpNumberFieldTamePlaces (K := K) n)
  obtain ⟨P,hP,hPr⟩ := (Ring.not_isField_iff_exists_prime (R := 𝓞 K)).mp (RingOfIntegers.not_isField K)
  let w₀ : HeightOneSpectrum (𝓞 K) := ⟨P,hPr,hP⟩
  obtain ⟨V₀,hV₀⟩ := kpLinearSphericalProjection_eventually_ne_zero S hspl hsph
  refine ⟨insert w₀ ((eventually_cofinite.mp htame).toFinset ∪ V₀),?_⟩
  intro V hV htV G W _ _ τ D hτ hcomp L μ hμ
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
  have hne : V.Nonempty := ⟨w₀,hV (Finset.mem_insert_self ..)⟩
  have hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n := by
    intro w
    by_contra hw
    exact w.property (hV (Finset.mem_insert_of_mem (Finset.mem_union_left _
      ((eventually_cofinite.mp htame).mem_toFinset.mpr hw))))
  have hproj := hV₀ V (fun _ hx => hV (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
  obtain ⟨m,hm,hc'⟩ := H K n heven hζ C e he heK ν hν hn V hv hne D (fun v => (hcomp v).2.2) μ
  let : MeasurableSpace (InfiniteAdelicGL K 2) := borel _
  have : BorelSpace (InfiniteAdelicGL K 2) := ⟨rfl⟩
  obtain ⟨μ₀,hμ₀,𝕜,inst,w,hk⟩ := hc'
  let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜) := ⟨rfl⟩
  obtain ⟨p,ha,hU⟩ := exists_kpSplitSignedOrdinaryTrace K V e he μ₀ (factors w)
    S hspl hfix hproj (placeMass w μ₀ (unitaryLaw w)) (placeMass_unbounded w μ₀ (unitaryLaw w)) m
  obtain ⟨T,hT,heq⟩ := hk p ha
  let t₀ := p.tests K (factors w)
  let U := kpSignedOrdinaryTrace K V e he μ₀ t₀.1 t₀.2 p.coeff m
  let j := fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs
  have hj : ∀ p q, p ≠ q → ∀ g h, Commute (j p g) (j q h) := by
    intro p q hpq g h
    exact kpFinitePlaceAdelicEmbedding_commute (hJ := hJ) (hs := hs) (fun h => hpq (Subtype.ext h))
      (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 hc ρ g) (kpFinitePlaceTwistedCoverEquiv hζ q.val 0 hc ρ h)
  obtain ⟨I, X, z, R, hX, hz, hex⟩ := C.exists_genuineMoments V hv hν μ j kpRankTwoTamePowerAction hj hT
  refine ⟨m, hm, I, X, hX, ?_⟩
  intro E ha hmod π hπ hp
  obtain ⟨a, ha'⟩ := hex E ha hmod π hπ hp
  obtain ⟨J', x, y, R', hx, hy, haux, hB⟩ := kpRankTwoOrdinaryMoments K S hspl t ht V htV
  obtain ⟨B, M, hM, ⟨f₀, hn₀⟩, hB'⟩ := hU
  have hcompB f := (hB' f).2.2.2.1
  rw [hcompB f₀] at hn₀
  obtain ⟨b, hb, htrace⟩ := exists_kpLinearClosureTestProduct_factor S hspl V e he m τ hτ
    (fun v => (hcomp v).1) (fun v => (hcomp v).2.1) M hM
    (fun f => (hcompB f) ▸ (hB' f).2.2.1) ⟨f₀, hn₀⟩
  refine KPRankTwoSelbergMoments.of_normalized (T := T) (U := U) (a := a) (b := b)
    hz ha' hx hy haux hb ?_ heq
  intro f
  obtain ⟨c, hsum, hc'⟩ := hB (B f) (hB' f).1 (hB' f).2.1
  refine ⟨c, hsum, fun l => ⟨(hc' l).1, ?_⟩⟩
  refine ((hB' f).2.2.2.2 l).trans ?_
  rw [(hc' l).2, hcompB f, htrace f]

end Langlands.KazhdanPatterson
