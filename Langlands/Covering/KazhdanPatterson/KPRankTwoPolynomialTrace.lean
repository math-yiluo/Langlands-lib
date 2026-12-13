import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceExpansion
import Langlands.Covering.KazhdanPatterson.KPSphericalPolynomialBound
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalTransfer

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

open GeneralLinear.Iwasawa (diagonalUnits)

set_option maxHeartbeats 1500000 in
/-- At a place where the spherical coordinates agree, ask for a pair of full
irreducible principal series with parameters related by the power sections. -/
def KPOutsidePrincipalPair {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    {J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    [∀ w, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        w).Extension]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    {σ : RationalGL K 2 →*
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).cocycle.Extension}
    (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) σ))
    (hν : IsKPQuotientRightInvariant _ _ ν) (S : CuspidalOperatorRealization K 1)
    (Y : Submodule ℂ (Lp ℂ 2 ν)) : Prop :=
  let F := (HeightOneSpectrum.adicAbv K v).Completion
  let H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
  let G := kpFinitePlaceTwistedCocycle hζ v 0 hc ρ
  let A := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ
  ∃ (D : LocalSplitData (projection G))
    (hG : ∀ t u : Fin 2 → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (P : KPPrincipalSeriesCharacter G D (kpFinitePlaceCoefficientCharacter hζ v ε hε)),
    letI := D.topology
    let π := (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation
    let τ := P.rankTwoTransfer A H hG (kpFinitePlace_rootsOfUnity_pow v)
    @IsHomeomorph _ _ _ D.topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v 0 hc ρ).symm) ∧
    π.IsIrreducible ∧ τ.IsIrreducible ∧
    IsKPL2RightTranslationIsotypic ν hν π (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) Y ∧
    IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e v).toRingHom))

/-- A direct trace comparison with polynomial tests at the good places and
a single nonzero coefficient at infinity. -/
def KPRankTwoPolynomialTrace {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (C : PositiveRankCuspidalClass K) (V : Finset (Global.FinitePlace K)) {I F G : Type}
    (pair : I → Global.FinitePlace K → Prop) (P : F → G → Prop) (p : I → G → ℂ) (q : F → ℂ) : Prop :=
  let W := {v // v ∉ V}
  ∃ (J : Type) (w₀ : W) (x : I ⊕ J → W → ℝ) (t : W → ℝ),
    (∀ w, t w ∈ Set.Icc 0 1) ∧
    (∀ i w, x i w ∈ Set.Icc 0 1) ∧
    (∀ i w, x (.inl i) w = t w → pair i w.val) ∧
    (∀ j, ∃ (D : IsobaricData K) (s : SpectralSystem (Global.FinitePlace K) C.rank)
        (u : SpectralSystem (Global.FinitePlace K) D.rank),
        D ≠ IsobaricData.ofCuspidal C ∧
        PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} C s ∧
        IsobaricData.HasSpectralSystem.{0, 0} D u ∧
        ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (hs : v ∉ s.exceptional) (hu : v ∉ u.exceptional),
          x (.inr j) ⟨v, hv⟩ = t ⟨v, hv⟩ → s.eulerPolynomial v hs = u.eulerPolynomial v hu) ∧
    ∃ (b : ℂ) (a : I → ℂ), b ≠ 0 ∧ ∀ f ft, P f ft → ∃ z : J → ℂ,
      ∀ (T : Finset W) (R : W → Polynomial ℝ),
        KPSphericalPolynomialBound (fun i => x i w₀) (t w₀)
          (fun i => (∏ w ∈ T, (R w).eval (x i w)) • Sum.elim (fun l => a l * p l ft) z i)
          ((∏ w ∈ T, (R w).eval (t w)) • (b * q f))

set_option maxHeartbeats 6000000 in
/-- The direct polynomial comparison for an even rank-two cover at twist zero. -/
def KPRankTwoPolynomialTraceStatement : Prop :=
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
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V →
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
    (ι : Type) (X : ι → Submodule ℂ (Lp ℂ 2 ν)) (U : ι → V → Type)
    (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i) ∧
      ∀ v : V, IsKPL2RightTranslationIsotypic ν hν (π i v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs) (X i) ∧
        (π i v).IsIrreducible) ∧
    KPRankTwoPolynomialTrace (PositiveRankCuspidalClass.ofFixedRank S.isoClass) V
      (fun i v => KPOutsidePrincipalPair hζ v hc ρ hJ s hs ε hε e ν hν S (X i))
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

end Langlands.KazhdanPatterson
