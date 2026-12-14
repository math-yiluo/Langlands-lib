import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryMoments
import Langlands.Covering.KazhdanPatterson.KPLinearTestProduct
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoGenuineTrace
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerTransformation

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

/-- A family of discrete traces on the ordinary quotient, with a prescribed
form and a nonvanishing test on its distinguished cuspidal compression. -/
def IsRankTwoOrdinaryTrace {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (S : CuspidalOperatorRealization K 1) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (V : Finset (Global.FinitePlace K))
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm) :
    let L := fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion
    letI : ∀ v, MeasurableSpace (L v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (L v) := fun _ => ⟨rfl⟩
    ∀ m : ∀ v, Measure (L v), [∀ v, IsHaarMeasure (m v)] →
      ((∀ v, SchwartzBruhat (L v)) → List ({v // v ∉ V} × ℕ × ℤ) → ℂ) → Prop :=
  let L := fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion
  letI : ∀ v, MeasurableSpace (L v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (L v) := fun _ => ⟨rfl⟩
  fun m _ T =>
  let H := CanonicalL2 K 1
  let P := cuspidalRealizationClosure K 1 S
  ∃ (B : (∀ v, SchwartzBruhat (L v)) → H →L[ℂ] H) (M : P →L[ℂ] P),
    (∀ v : V, ∀ g, M ∘L kpLinearClosureAction S hS (kpLinearTestPlace v.val (e v.val) 1 g) =
      kpLinearClosureAction S hS (kpLinearTestPlace v.val (e v.val) 1 g) ∘L M) ∧
    (∃ f, operatorTrace (kpLinearCompression K 1 (B f) ⟨S, hS⟩) ≠ 0) ∧
    ∀ f, (∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) 1,
      canonicalL2LocalAction K 1 v g (B f x) = B f x) ∧
      IsTraceClass (ordinaryDiscrete (K := K) (B f)) ∧
      IsTraceClass (kpLinearCompression K 1 (B f) ⟨S, hS⟩) ∧
      kpLinearCompression K 1 (B f) ⟨S, hS⟩ = kpLinearClosureTestProduct S hS V e he m f ∘L M ∧
      ∀ l, T f l = operatorTrace (ordinaryDiscrete (K := K) (ordinaryWordOperator (K := K) V l * B f))


/-- Comparison of operator traces with the continuous contributions retained. -/
def KPRankTwoOperatorComparisonStatement : Prop :=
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
  ∀ (S : CuspidalOperatorRealization K 1) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S),
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v)) →
  ∀ (t : SpectralSystem (Global.FinitePlace K) 2),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t →
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V → t.exceptional ⊆ V →
  ∃ hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ).Extension
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ)))
    (hτ : ∀ v, IsAdmissible (τ v)),
    (∀ v : V, (τ v).IsIrreducible ∧ IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom))) →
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
  ∃ (m : ∀ v, Measure (L v)) (_ : ∀ v, IsHaarMeasure (m v))
    (T : (∀ v, SchwartzBruhat (G v)) → Words → ℂ) (U : (∀ v, SchwartzBruhat (L v)) → Words → ℂ),
    C.IsGenuineTrace V hv hν μ j T ∧ IsRankTwoOrdinaryTrace S hS V e he m U ∧
    ∀ (f : ∀ v, SchwartzBruhat (L v)) (ft : ∀ v, SchwartzBruhat (G v)),
        (∀ v : V, IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property).val (ft v) ∧
        ∀ x : L v, JacquetLanglands.IsRegularSemisimple (x ^ n) →
          KPHeckeIntegralIdentity (kpFinitePlaceTwistedCocycle hζ v.1 0 C.hc C.ρ) (f v) (ft v) x
            (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v.1)
              (WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v.1 0 C.hc C.ρ)
              (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) 0 x)) →
    ∃ t₁ t₂ : Words → ℂ, LineTrace t₁ ∧ LineTrace t₂ ∧ ∀ l, T ft l + t₁ l = U f l + t₂ l

/-- The operator comparison and the genuine local and ordinary discrete
expansions suffice for the mixed moments. -/
theorem kpRankTwoSelbergMoments_of_operators (H : KPRankTwoOperatorComparisonStatement)
    (HG : KPRankTwoTamePowerActionStatement) (HO : KPRankTwoOrdinaryMomentsStatement) :
    KPRankTwoSelbergMomentsStatement := by
  classical
  intro K _ _ _ n _ heven hζ hc ρ J hJ s hs hcoeff hTor top group hopen hloc ε hε e he heK
    ν hν hn hf S hspl hsph hmet t ht
  let C : KPTraceCoverData hζ 2 0 :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, top, group, hopen, hloc, ⟨ε, hε⟩⟩
  obtain ⟨V₀, hV₀⟩ := H K n heven hζ C e he heK ν hν hn S hspl hsph hmet t ht
  refine ⟨V₀, ?_⟩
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
  obtain ⟨hv, hv'⟩ := hV₀ V hV htV
  obtain ⟨m, hm, T, U, hT, hU, heq⟩ := hv' W τ D hτ (fun v => ⟨(hcomp v).1, (hcomp v).2.1⟩) μ
  let j := fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs
  have hj : ∀ p q, p ≠ q → ∀ g h, Commute (j p g) (j q h) := by
    intro p q hpq g h
    exact kpFinitePlaceAdelicEmbedding_commute (hJ := hJ) (hs := hs) (fun h => hpq (Subtype.ext h))
      (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 hc ρ g) (kpFinitePlaceTwistedCoverEquiv hζ q.val 0 hc ρ h)
  obtain ⟨I, X, z, R, hX, hz, hex⟩ := C.exists_genuineMoments V hv hν μ j HG hj hT
  refine ⟨m, hm, I, X, hX, ?_⟩
  intro E ha hmod π hπ hp
  obtain ⟨a, ha'⟩ := hex E ha hmod π hπ hp
  obtain ⟨J', x, y, R', hx, hy, haux, hB⟩ := HO K S hspl t ht V htV
  obtain ⟨B, M, hM, ⟨f₀, hn₀⟩, hB'⟩ := hU
  have hcompB f := (hB' f).2.2.2.1
  rw [hcompB f₀] at hn₀
  obtain ⟨b, hb, htrace⟩ := exists_kpLinearClosureTestProduct_factor S hspl V e he m τ hτ
    (fun v => (hcomp v).1) (fun v => (hcomp v).2.1) M hM
    (fun f => (hcompB f) ▸ (hB' f).2.2.1) ⟨f₀, hn₀⟩
  refine KPRankTwoSelbergMoments.of_traces (T := T) (U := U) (a := a) (b := b)
    hz ha' hx hy haux hb ?_ heq
  intro f
  obtain ⟨c, hsum, hc'⟩ := hB (B f) (hB' f).1 (hB' f).2.1
  refine ⟨c, hsum, fun l => ⟨(hc' l).1, ?_⟩⟩
  rw [(hB' f).2.2.2.2 l, (hc' l).2, hcompB f, htrace f]

end Langlands.KazhdanPatterson
