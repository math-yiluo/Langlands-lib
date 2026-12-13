import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement
import Langlands.Covering.KazhdanPatterson.KPSatakeExpansion
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof

/-! # Simultaneous spectral expansion with spherical Hecke variables -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.Unramified Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals

/-- A realization and an attached system unramified off the indicated set. -/
abbrev KPSphericalCuspidalFamily {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] (n r : ℕ)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (V : Finset (Global.FinitePlace K)) :=
  {i : CuspidalOperatorRealization K r × SpectralSystem (Global.FinitePlace K) (r + 1) //
    i.2.exceptional ⊆ V ∧
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} i.1.isoClass i.2 ∧
    CuspidalPairPoles.IsTrivialOnSplitCentre i.1 ∧
    IsCuspidalRealizationSphericalAtInfinity i.1 ∧
    ∀ v, IsKPMeticLocalComponent n i.1 v (e v)}

set_option maxHeartbeats 4500000 in
/-- Unisolated comparison at each norm with simultaneous prescriptions on
cuspidal singletons and their genuine discrete fibres. -/
def KPInvariantSpectralExpansionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ), KPMezoAssumptionOne n (r' + 1) c →
  ∀ (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V →
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  ∀ (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ))),
    (∀ v : V, @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 c hc ρ).symm)) →
  letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r' + 1)
    exact (D v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)],
  ∀ (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, Langlands.Analysis.IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) →
    (sSup B).topologicalClosure = Langlands.Analysis.discretePart (kpL2RightAction ν hν) →
  let I := KPSphericalCuspidalFamily n r' e V
  let X := Submodule ℂ (Lp ℂ 2 ν)
  let C := fun i : I => PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass
  let p := fun (i : I) (w : {v // v ∉ V}) =>
    i.val.2.eigenvalues w.val (fun hw => w.property (i.property.1 hw))
  let L := fun (i : I) (x : X) => x ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε x ∧
    ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν i.val.1 x
  ∃ (_ : MeasurableSpace (InfiniteAdelicGL K (r' + 1)))
    (_ : BorelSpace (InfiniteAdelicGL K (r' + 1)))
    (m : Measure (InfiniteAdelicGL K (r' + 1))) (_ : m.IsHaarMeasure)
    (H : I ⊕ X → Type) (_ : ∀ i, NormedAddCommGroup (H i))
    (_ : ∀ i, InnerProductSpace ℂ (H i)) (_ : ∀ i, CompleteSpace (H i))
    (σ : ∀ i, InfiniteAdelicGL K (r' + 1) →* (H i →L[ℂ] H i))
    (A : ∀ i, SmoothCompactKernel K (r' + 1) → (H i →L[ℂ] H i)),
    (∀ i, IsIrreducibleUnitaryRepresentation (σ i)) ∧
    (∀ i g, IsIntegratedOperator m (σ i) g (A i g)) ∧
    ∃ d : I ⊕ X → ℝ, ∀ (t : ℝ)
      (f : ∀ v, SchwartzBruhat (G v)), (∀ v : V,
        IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε).val (f v)) →
    ∀ g : SmoothCompactKernel K (r' + 1), ∃ (b : X → ℂ) (l : IsobaricData K → ℂ),
      KPFiniteSatakeExpansion V r' b l C p L ∧
      (∀ x, b x ≠ 0 → x ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε x) ∧
      (∀ (i : I) (x : X), L i x →
        ∀ (U : V → Type) [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
          (π : ∀ v, Representation ℂ (G v) (U v)) (hπ : ∀ v, IsAdmissible (π v)),
          (∀ v : V, IsKPL2RightTranslationIsotypic ν hν (π v)
            (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c hc ρ hJ s hs) x ∧
              (π v).IsIrreducible) →
          b x = (if d (.inr x) = t then ∏ v, Character.distribution (μ v) (π v) (hπ v) (f v)
            else 0) * operatorTrace (A (.inr x) g)) ∧
      ∀ (i : I)
        (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
        (τ : ∀ v : V, Representation ℂ
          (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
        (Wt : V → Type) [∀ v, AddCommGroup (Wt v)] [∀ v, Module ℂ (Wt v)]
        (τt : ∀ v, Representation ℂ (G v) (Wt v)),
        (∀ v : V, IsCuspidalRealizationLocalComponent i.val.1 v.1
            (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
          IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
            (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
            (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
            (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (τt v) (τ v)) →
        ∀ ht : ∀ v, IsAdmissible (τt v),
          l (IsobaricData.ofCuspidal (C i)) =
            (if d (.inl i) = t then ∏ v, Character.distribution (μ v) (τt v) (ht v) (f v)
              else 0) * operatorTrace (A (.inl i) g)

set_option maxHeartbeats 6000000 in
/-- Isolate the chosen cuspidal class inside the simultaneous comparison.
The exceptional set of its attached system is included in the test set. -/
theorem kpCuspidalFixedNormTrace_of_invariantSpectralExpansion
    (h : KPInvariantSpectralExpansionStatement) : KPCuspidalFixedNormTraceStatement := by
  classical
  intro K _ _ _ n _ hζ r' hr c hc1 hc ρ J hJ s hs hcoeff hTor _ _ hOpen hproj ε hε e he heK
    ν hν hne hfin S hS hsph hmet
  obtain ⟨V₀, hV₀⟩ := h K n hζ r' hr c hc1 hc ρ J hJ s hs hcoeff hTor hOpen hproj ε hε e he heK
    ν hν hne hfin
  obtain ⟨u, hu⟩ := Automorphic.Unramified.cuspidalSpectralAttachmentExistence.{0, 0} K r' S
  refine ⟨V₀ ∪ u.exceptional, ?_⟩
  intro V hV G W _ _ τ D Wt _ _ τt htau μ _ ht B hB horth hsum ι U _ _ π hπ hiso
  let i : KPSphericalCuspidalFamily n r' e V :=
    ⟨(S, u), (Finset.union_subset_iff.mp hV).2, hu, hS, hsph, hmet⟩
  obtain ⟨ms, bs, m, hm, H, nH, iH, cH, σ, A, hσ, hA, d, htest⟩ :=
    hV₀ V (Finset.union_subset_iff.mp hV).1 D (fun v => (htau v).2.1) μ B hB horth hsum
  let j : Option ι → KPSphericalCuspidalFamily n r' e V ⊕ Submodule ℂ (Lp ℂ 2 ν) :=
    fun k => Option.elim k (.inl i) (fun x => .inr x.val)
  refine ⟨ms, bs, m, hm, fun k => H (j k), fun k => nH (j k), fun k => iH (j k),
    fun k => cH (j k), fun k => σ (j k), fun k => A (j k), fun k => hσ (j k),
    fun k => hA (j k), fun k => d (j k), ?_⟩
  intro t f g
  obtain ⟨b, l, hexp, -, hb, hl⟩ := htest t f.val f.property g
  apply KPHeckeExpansion.toMoment
  refine KPSatakeExpansion.specialize hexp i u hu (fun _ _ => rfl) ?_ ?_
  · rw [hl i W τ Wt τt (fun v => ⟨(htau v).1, (htau v).2.2⟩) ht]
    simp only [j, Option.elim_none]
    by_cases hdt : d (.inl i) = t <;> simp only [hdt, ite_true, ite_false, neg_mul, zero_mul, neg_zero]
  · intro x
    exact hb i x.val x.property (U x) (π x) (hπ x) (hiso x)

end Langlands.KazhdanPatterson
