import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalTrace
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre
import Langlands.Covering.KazhdanPatterson.KPTraceCentralAverages

/-! # Local matching and trace invariance in the prescribed sector -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.Classification (HasScalarCharacter)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r' : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "jᵥ" => kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c hc ρ hJ s hs v

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  {ε : rootsOfUnity n K →* ℂˣ} {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
  {Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ}

open HarmonicAnalysis
set_option maxHeartbeats 650000

variable [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K r'}
  {e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W}
  {χ : (HeightOneSpectrum.adicAbv K v).Completionˣ →* ℂˣ}

/-- The character supplied with an ordinary component agrees with the idele
restriction in the power relation on the adelic centre. -/
theorem IsCuspidalRealizationLocalComponent.scalar_eq_place
    (hω : S.HasCentralCharacter ω)
    (ht : IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (hχ : HasScalarCharacter τ GeneralLinear.scalar χ) (he : Continuous e.symm)
    (heK : ∀ x : K, e (algebraMap K (FiniteCompletion K v) x) = algebraMap K Fᵥ x)
    (a : Fᵥˣ) : χ a = centralIdeleCharacter K ω (kpPlaceIdeleInclusion (.inl v) a) := by
  rw [eq_kpTraceLocalCharacter hω v e ht hχ]
  exact congrArg (centralIdeleCharacter K ω)
    (finiteIdeleInclusion_of_completion_equiv v e he heK a)

variable [MeasurableSpace (HeightOneSpectrum.adicAbv K v).Completionˣ]
  [MeasurableSpace (Subgroup.center (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension)]
  {μZ : Measure (HeightOneSpectrum.adicAbv K v).Completionˣ}
  {μZt : Measure (Subgroup.center (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension)}
  {f f' : GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion → ℂ}
  {ft ft' : (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension → ℂ}

/-- Match the two averages for just the prescribed covered character. -/
def AreKPFixedCentreMatching (Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ)
    (χ : Fᵥˣ →* ℂˣ) (μZ : Measure Fᵥˣ) (μZt : Measure (Subgroup.center (σᵥ).Extension))
    (f : GeneralLinear (r' + 1) Fᵥ → ℂ) (ft : (σᵥ).Extension → ℂ) : Prop :=
  ∀ x : GeneralLinear (r' + 1) Fᵥ, JacquetLanglands.IsRegularSemisimple (x ^ n) →
    KPHeckeIntegralIdentity σᵥ (glCentralAverage μZ χ f) (centerAverage μZt (Ωᵥ Ω) ft) x
      (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c x)

/-- Specialize simultaneous matching to the prescribed character, using the
scalar action of the ordinary component appearing in the comparison. -/
theorem IsKPCompatibleCentralCharacter.component_matching
    (h : IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω)
    (hε : Function.Injective ε) (hω : S.HasCentralCharacter ω)
    (ht : IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (hχ : HasScalarCharacter τ GeneralLinear.scalar χ) (he : Continuous e.symm)
    (heK : ∀ x : K, e (algebraMap K (FiniteCompletion K v) x) = algebraMap K Fᵥ x)
    (hm : AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) μZ μZt χ f ft) :
    AreKPFixedCentreMatching hζ c hc ρ hJ s hs v Ω χ μZ μZt f ft :=
  h.finite_matching hζ c hc ρ hJ s hs v hε χ
    (ht.scalar_eq_place v hω hχ he heK) hm

variable {hζ c hc ρ hJ s hs v}

omit [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension] [CompactSpace (AdeleQuotient K)] in
theorem AreKPFixedCentreMatching.congr
    (hm : AreKPFixedCentreMatching hζ c hc ρ hJ s hs v Ω χ μZ μZt f ft)
    (hf : glCentralAverage μZ χ f = glCentralAverage μZ χ f')
    (ht : centerAverage μZt (Ωᵥ Ω) ft = centerAverage μZt (Ωᵥ Ω) ft') :
    AreKPFixedCentreMatching hζ c hc ρ hJ s hs v Ω χ μZ μZt f' ft' := by
  unfold AreKPFixedCentreMatching
  rw [← hf, ← ht]
  exact hm

omit [CompactSpace (AdeleQuotient K)] [MeasurableSpace (HeightOneSpectrum.adicAbv K v).Completionˣ] in
/-- Every irreducible local component of a subspace in the prescribed sector
has the same trace on two representatives of the same covered average. -/
theorem HasKPCentralAction.finite_distribution_eq
    {ν : Measure (KPAutomorphicQuotient D₀ σ)}
    {hν : IsKPQuotientRightInvariant D₀ σ ν} {V : Submodule ℂ (Lp ℂ 2 ν)}
    {U : Type} [AddCommGroup U] [Module ℂ U] {π : Representation ℂ (σᵥ).Extension U}
    (h : HasKPCentralAction ν hν Ω V) (hp : IsKPL2RightTranslationIsotypic ν hν π jᵥ V)
    (hi : π.IsIrreducible)
    [TopologicalSpace (σᵥ).Extension] [IsTopologicalGroup (σᵥ).Extension]
    [T2Space (σᵥ).Extension] [LocallyCompactSpace (σᵥ).Extension]
    [SecondCountableTopology (σᵥ).Extension] [TotallyDisconnectedSpace (σᵥ).Extension]
    [MeasurableSpace (σᵥ).Extension] [BorelSpace (σᵥ).Extension]
    [BorelSpace (Subgroup.center (σᵥ).Extension)] [μZt.IsHaarMeasure]
    (μ : Measure (σᵥ).Extension) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ha : IsAdmissible π) {g g' : SchwartzBruhat (σᵥ).Extension}
    (he : centerAverage μZt (Ωᵥ Ω) g = centerAverage μZt (Ωᵥ Ω) g') :
    Character.distribution μ π ha g = Character.distribution μ π ha g' :=
  distribution_eq_of_centerAverage_eq_haar μ μZt ha (h.finite_scalar hζ c hc ρ hJ s hs v hp hi) he

end Langlands.KazhdanPatterson
