import Langlands.Covering.KazhdanPatterson.KPRankTwoSelbergLines
import Langlands.Covering.KazhdanPatterson.KPRankTwoMeticComponentRefinement
import Langlands.Covering.KazhdanPatterson.KPIrreducibleMeticLocalComponentLiftStatement
import Langlands.Global.GlobalPlaceTopologyFacts

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Unramified
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution
open scoped ContDiff

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open RankTwoMoments

/-- The automorphic comparison on products of trace powers and integer
powers of the determinant, expressed in unramified parameters. -/
def KPRankTwoSelbergMoments {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] (S : CuspidalOperatorRealization K 1)
    (t : SpectralSystem (Global.FinitePlace K) 2) (V : Finset (Global.FinitePlace K))
    {I F G : Type} (source : I → Global.FinitePlace K → (Fin 2 → ℂˣ) → Prop)
    (P : F → G → Prop) (p : I → G → ℂ) (q : F → ℂ) : Prop :=
  let W := {v // v ∉ V}
  ∃ (J : Type) (z : I ⊕ J → W → Pair) (y : W → Pair) (R : W → ℝ),
    (∀ k w, Hermitian (z k w) ∧ ‖RankTwoMoments.trace (z k w)‖ ≤ R w) ∧
    (∀ w : W, ∀ ht : w.val ∉ t.exceptional, Eigenvalues.ofTuple (y w) = t.eigenvalues w.val ht) ∧
    (∀ i w, source i w.val (z (.inl i) w)) ∧
    (∀ j, ∃ (m : ℕ) (a : Fin m → PositiveRankCuspidalClass K),
      Finset.univ.val.map a ≠ IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ∧
      KPIsobaricBlockProduct (V := V) a (fun w => Eigenvalues.ofTuple (z (.inr j) w))) ∧
    ∃ (b : ℂ) (a : I → ℂ), b ≠ 0 ∧ ∀ f ft, P f ft → ∃ c : J → ℂ,
      LineMoments z y (Sum.elim (fun i => a i * p i ft) c) (b * q f)

set_option maxHeartbeats 6000000 in
/-- Mixed moments from the rank-two automorphic trace formulas at even degree and twist zero. -/
def KPRankTwoSelbergMomentsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n] (_hn : Even n)
    (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ S : CuspidalOperatorRealization K 1, CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v)) →
  ∀ (t : SpectralSystem (Global.FinitePlace K) 2),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t →
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V → t.exceptional ⊆ V →
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ).Extension
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ)))
    (hτ : ∀ v, IsAdmissible (τ v)),
    (∀ v : V, (τ v).IsIrreducible ∧ IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 0 hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 0 hc ρ).symm)) →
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
  let L := fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion
  haveI : ∀ v, T2Space (L v) := fun _ => LocalFieldTopology.generalLinear_t2Space _ 2
  haveI : ∀ v, LocallyCompactSpace (L v) := fun _ => LocalFieldTopology.generalLinear_locallyCompactSpace _ 2
  haveI : ∀ v, TotallyDisconnectedSpace (L v) := fun _ => LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ 2
  letI : ∀ v, MeasurableSpace (L v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (L v) := fun _ => ⟨rfl⟩
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)],
  ∃ (m : ∀ v, Measure (L v)) (_ : ∀ v, IsHaarMeasure (m v))
    (ι : Type) (X : ι → Submodule ℂ (Lp ℂ 2 ν)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i)) ∧
    ∀ (U : ι → V → Type)
    (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i (v : V), IsKPL2RightTranslationIsotypic ν hν (π i v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs) (X i) ∧
        (π i v).IsIrreducible) →
    KPRankTwoSelbergMoments S t V
      (fun i v => KPOutsidePrincipalEmbedding hζ v hc ρ hJ s hs ε hε ν hν (X i))
      (fun (f : ∀ v, SchwartzBruhat (L v)) (ft : ∀ v, SchwartzBruhat (G v)) =>
        ∀ v : V, IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε).val (ft v) ∧
        ∀ x : L v, JacquetLanglands.IsRegularSemisimple (x ^ n) →
          KPHeckeIntegralIdentity (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ) (f v) (ft v) x
            (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v.1)
              (WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v.1 0 hc ρ)
              (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) 0 x))
      (fun i ft => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (ft v))
      (fun f => ∏ v, Character.distribution (m v) (τ v) (hτ v) (f v))


open Langlands.Correspondence Langlands.BaseChange CompletionPadic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) (r : ℕ) :
    IsInvInvariant (sphericalHaar F r) := sphericalHaar_isInvInvariant F r
local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) (r : ℕ) :
    IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

set_option maxHeartbeats 2000000 in
/-- Use the full spherical algebra over each finite completion. -/
theorem KPRankTwoSelbergMoments.comparison {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K 1}
    {t : SpectralSystem (Global.FinitePlace K) 2} {V : Finset (Global.FinitePlace K)}
    {I F G : Type} {source : I → Global.FinitePlace K → Pair → Prop}
    {P : F → G → Prop} {p : I → G → ℂ} {q : F → ℂ}
    (h : KPRankTwoSelbergMoments S t V source P p q)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (ht : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t)
    (hV : t.exceptional ⊆ V) : KPRankTwoSelbergComparison S t V source P p q := by
  obtain ⟨J, z, y, R, hz, hy, hsource, haux, b, a, hb, hm⟩ := h
  have : Infinite (Global.FinitePlace K) := numberField_finitePlaces_infinite K
  obtain ⟨v₀,hv₀⟩ := Infinite.exists_notMem_finset V
  let W := {v // v ∉ V}
  let w₀ : W := ⟨v₀,hv₀⟩
  let E := fun w : W => padicField w.val
  refine ⟨J, w₀, fun w => SphericalHeckeAlgebra (E w) 1, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun w => U (E w), fun w => D (E w),
    fun k w => eval (E w) (z k w), fun w => eval (E w) (y w), fun w => radius (R w) (y w),
    z, y, fun w => radius_pos _ _, ?_, ?_, ?_, fun _ _ => ⟨eval_U _ _, eval_D _ _⟩,
    fun _ => ⟨eval_U _ _, eval_D _ _⟩, ?_, hsource, ?_, b, a, hb, ?_⟩
  · intro k w
    apply le_radius _ _ _ _ (hz k w).1
    exact (hz k w).2.trans ((le_abs_self _).trans (le_add_of_nonneg_right (by norm_num)))
  · intro k w
    exact ⟨eval_star _ (hz k w).1 _, eval_star _ (hz k w).1 _⟩
  · intro w
    have hv : w.val ∉ t.exceptional := fun hw => w.property (hV hw)
    have hu := kpUnitarySatakeParameter_of_splitCentre S hS t ht w.val hv
    rw [← hy w hv] at hu
    have hc := kpSatakeEvaluation_spec (E w) (Eigenvalues.ofTuple (y w))
    exact ⟨(hu.bound_star hc _).2, (hu.bound_star hc _).2⟩
  · intro w hw
    rw [hy w hw]
    rfl
  · intro j
    obtain ⟨m, A, ha, hp⟩ := haux j
    obtain ⟨s, hs, he⟩ := hp.isobaric
    exact ⟨_, s, ha, hs, he⟩
  · intro f ft hP
    obtain ⟨c, hc⟩ := hm f ft hP
    exact ⟨c, hc.insertions hz (q := fun w => residuePrime w.val) E w₀⟩

set_option maxHeartbeats 6000000 in
/-- The automorphic moment formula suffices for the spherical comparison. -/
theorem kpRankTwoSelbergComparison_of_moments (H : KPRankTwoSelbergMomentsStatement) :
    KPRankTwoSelbergComparisonStatement := by
  classical
  intro K _ _ _ n _ heven hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc ε hε e he heK
    ν hν hn hf S hspl hsph hmet t ht
  have hi (v) : IsKPIrreducibleMeticLocalComponent n S v (e v) :=
    kpRankTwoMeticComponentRefinement K n S v (e v) (he v).1 (he v).2 (hmet v)
  obtain ⟨V₀, hV₀⟩ := H K n heven hζ hc ρ J hJ s hs hcoeff hTor hopen hloc ε hε e he heK
    ν hν hn hf S hspl hsph hi t ht
  refine ⟨V₀ ∪ t.exceptional, ?_⟩
  intro V hV G W _ _ τ D hτ hcomp
  obtain ⟨hV₀', htV⟩ := Finset.union_subset_iff.mp hV
  dsimp only
  intro μ hμ
  obtain ⟨m, hm, I, X, hd, hr⟩ := hV₀ V hV₀' htV W τ D hτ hcomp μ
  refine ⟨m, hm, I, X, hd, ?_⟩
  intro U ha hmod π hπ hp
  exact (hr U ha hmod π hπ hp).comparison hspl ht htV

end Langlands.KazhdanPatterson
