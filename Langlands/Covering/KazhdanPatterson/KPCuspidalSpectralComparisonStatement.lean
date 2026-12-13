import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftedTraceIdentityStatement
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationStatement
import Mathlib.Analysis.InnerProductSpace.Orthogonal

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.HarmonicAnalysis MeasureTheory.Measure
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals

/-- Signed spectral comparison with unramified Hecke variables. The members of the
specified fibre are indexed by `some i`, the linear term by `none`. The remaining
spectral terms have at least one different Hecke eigencharacter. -/
def KPHeckeSpectralComparison (K : Type) [Field K] [NumberField K] (r : ℕ)
    (W ι F : Type) (c : F → Option ι → ℂ) : Prop :=
  ∃ (_ : MeasurableSpace (InfiniteAdelicGL K r)) (_ : BorelSpace (InfiniteAdelicGL K r))
    (m : Measure (InfiniteAdelicGL K r)) (_ : m.IsHaarMeasure)
    (H : Option ι → Type) (_ : ∀ i, NormedAddCommGroup (H i))
    (_ : ∀ i, InnerProductSpace ℂ (H i)) (_ : ∀ i, CompleteSpace (H i))
    (σ : ∀ i, InfiniteAdelicGL K r →* (H i →L[ℂ] H i))
    (A : ∀ i, SmoothCompactKernel K r → (H i →L[ℂ] H i)),
    (∀ i, IsIrreducibleUnitaryRepresentation (σ i)) ∧
    (∀ i g, IsIntegratedOperator m (σ i) g (A i g)) ∧
    ∃ (J : Type) (R : W → Type) (_ : ∀ w, Semiring (R w)) (_ : ∀ w, Algebra ℂ (R w))
      (χ : Option ι ⊕ J → ∀ w, R w →ₐ[ℂ] ℂ)
      (b : F → SmoothCompactKernel K r → J → ℂ),
      (∀ i w, χ (.inl i) w = χ (.inl none) w) ∧
      (∀ j, ∃ w, χ (.inr j) w ≠ χ (.inl none) w) ∧
      (∀ w (h : R w), ∃ C : ℝ, ∀ k, ‖χ k w h‖ ≤ C) ∧
      (∀ w (h : R w), ∃ h' : R w, ∀ k, χ k w h' = starRingEnd ℂ (χ k w h)) ∧
      ∀ f g (T : Finset W) (h : ∀ w, R w),
        HasSum (fun k => Sum.elim (fun i => c f i * operatorTrace (A i g)) (b f g) k *
          ∏ w ∈ T, χ k w (h w)) 0

set_option maxHeartbeats 2400000 in
/-- Hecke spectral comparison for a metic cuspidal representation, with the
infinite-place factors retained and the discrete spectrum counted with multiplicity. -/
def KPCuspidalSpectralComparisonStatement : Prop :=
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
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V →
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ)))
    (Wt : V → Type) [∀ v, AddCommGroup (Wt v)] [∀ v, Module ℂ (Wt v)]
    (τt : ∀ v, Representation ℂ (G v) (Wt v)),
    (∀ v : V, IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 c hc ρ).symm) ∧
      IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
        (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (τt v) (τ v)) →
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
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)] (ht : ∀ v, IsAdmissible (τt v)),
  ∀ (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, Langlands.Analysis.IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) →
    (sSup B).topologicalClosure = Langlands.Analysis.discretePart (kpL2RightAction ν hν) →
  let ι := {X // X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧
    ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S X}
  ∃ (U : ι → V → Type) (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i (v : V), IsKPL2RightTranslationIsotypic ν hν (π i v)
      (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c hc ρ hJ s hs) i.val ∧
        (π i v).IsIrreducible) ∧
    KPHeckeSpectralComparison K (r' + 1) {v // v ∉ V} ι (∀ v, SchwartzBruhat (G v))
      (fun f k => Option.elim k (-(∏ v, Character.distribution (μ v) (τt v) (ht v) (f v)))
        (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)))

end Langlands.KazhdanPatterson
