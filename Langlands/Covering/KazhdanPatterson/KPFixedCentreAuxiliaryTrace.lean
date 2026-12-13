import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceExtraction

/-! # Two choices of auxiliary places in the fixed-centre product trace

Keep the supercuspidal place fixed and interchange the two other distinguished
places. The first comparison supplies a lift away from one place. Membership in
the span for the second comparison determines its missing component.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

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

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

variable {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  (ν : Measure (KPAutomorphicQuotient D₀ σ)) (hν : IsKPQuotientRightInvariant D₀ σ ν)
  (S : CuspidalOperatorRealization K r') (Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ)
  (a b d : HeightOneSpectrum (𝓞 K))

local notation "L" => fun v => IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S
local notation "E" => fun v => IsKPFinitePlaceEllipticComponent hζ v c hc ρ hJ s hs ε hε ν hν

/-- A cofinal system of product identities with auxiliary tests at `a,b` and
an essentially square-integrable target at a free place `d`. The first test
forces an elliptic lift at `a`. At `b` no local conclusion on the summands
is assumed. The span must cover the competitors elliptic at both test places. -/
def HasKPFixedCentreAuxiliaryTrace : Prop :=
  ∀ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∃ T : Finset (HeightOneSpectrum (𝓞 K)), a ∉ T ∧ b ∉ T ∧ d ∈ T ∧
    (∀ v ∈ V₀, v ≠ a → v ≠ b → v ∈ T) ∧
  let G := fun v : T => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  ∃ (W : T → Type) (_ : ∀ v, AddCommGroup (W v)) (_ : ∀ v, Module ℂ (W v))
    (τ : ∀ v : T, Representation ℂ
      (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : T, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ)))
    (Wt : T → Type) (_ : ∀ v, AddCommGroup (Wt v)) (_ : ∀ v, Module ℂ (Wt v))
    (τt : ∀ v, Representation ℂ (G v) (Wt v)),
    (∀ v : T, IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      (v.1 = d → JacquetLanglands.IsEssentiallySquareIntegrable (τ v)) ∧
      @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 c hc ρ).symm) ∧
      IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
        (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (τt v) (τ v)) ∧
  letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.1).Completion (r' + 1)
    exact (D v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  ∃ (μ : ∀ v, Measure (G v)) (_ : ∀ v, (μ v).IsHaarMeasure) (ht : ∀ v, IsAdmissible (τt v)),
    HasKPFixedCentreProductTrace ν hν ε Ω
      (fun X => E a X ∧ ∀ v ∉ T, v ≠ b → L v X)
      (fun Y => E a Y ∧ E b Y ∧ ∀ v ∉ T, v ≠ a → v ≠ b → L v Y)
      (fun v : T => kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c hc ρ hJ s hs) μ τt ht

variable {hζ c hc ρ hJ s hs ε hε e ν hν S Ω a b d}

local notation "Aux" => HasKPFixedCentreAuxiliaryTrace hζ c hc ρ hJ s hs ε hε e ν hν S Ω

/-- A single auxiliary comparison supplies all lifts except possibly at `b`.
The exceptional set `V₀` allows control of any specified finite set of failures
of a competing lift. -/
theorem HasKPFixedCentreAuxiliaryTrace.away
    (h : Aux a b d) (V₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ X, IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ HasKPCentralAction ν hν Ω X ∧
      E a X ∧ E d X ∧ (∀ v, v ≠ b → L v X) ∧
      ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y → HasKPCentralAction ν hν Ω Y →
        E a Y → E b Y → (∀ v ∉ V₀, L v Y) → Y = X := by
  obtain ⟨T, _, _, hd, hT, W, _, _, τ, D, Wt, _, _, τt, ht, μ, _, hτ, hsum⟩ := h V₀
  let G := fun v : T => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.1).Completion (r' + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  obtain ⟨X, hX, hΩ, ⟨ha, hout⟩, hiso, huniq⟩ := hsum.extract (fun v => (ht v).2.2.2.1)
  have hl (v : T) : IsKPFinitePlaceLocalLift hζ v.1 c hc ρ hJ s hs ε hε (τt v) (τ v) :=
    ⟨D v, (ht v).2.2⟩
  refine ⟨X, hX, hΩ, ha, ?_, ?_, ?_⟩
  · let w : T := ⟨d, hd⟩
    exact ⟨Wt w, W w, _, _, _, _, τt w, τ w, hiso w, hl w, (ht w).2.1 rfl⟩
  · intro v hv
    by_cases hmem : v ∈ T
    · let w : T := ⟨v, hmem⟩
      exact ⟨Wt w, W w, _, _, _, _, τt w, τ w, hiso w, (ht w).1, hl w⟩
    exact hout v hmem hv
  · intro Y hy hz hya hyb hyout
    exact huniq Y hy hz ⟨hya, hyb, fun v hv hne hne' =>
      hyout v (fun hv' => hv (hT v hv' hne hne'))⟩

/-- Two auxiliary comparisons give existence everywhere and uniqueness against
all quasi-lifts elliptic at `a,b`, in the prescribed full central character. -/
theorem HasKPFixedCentreAuxiliaryTrace.globalLift
    (hbd : Aux a b d) (hdb : Aux a d b) (hne : b ≠ d) :
    ∃ X, IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ HasKPCentralAction ν hν Ω X ∧
      (∀ v, L v X) ∧
      ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y → HasKPCentralAction ν hν Ω Y →
        (∀ᶠ v in cofinite, L v Y) → E a Y → E b Y → Y = X := by
  obtain ⟨X, hX, hΩ, ha, hd, hx, _⟩ := hbd.away ∅
  obtain ⟨Z, _, _, _, hb, hz, huniq⟩ := hdb.away {b}
  have he : X = Z := huniq X hX hΩ ha hd (fun v hv => hx v (by simpa using hv))
  subst Z
  have hall (v) : L v X := by
    by_cases hv : v = b
    · exact hz v (hv.symm ▸ hne)
    exact hx v hv
  refine ⟨X, hX, hΩ, hall, ?_⟩
  intro Y hy hyΩ hco hya hyb
  have hf : {v | ¬ L v Y}.Finite := hco
  obtain ⟨Z, _, _, _, _, _, hu⟩ := hbd.away hf.toFinset
  have hYZ := hu Y hy hyΩ hya hyb (fun v hv => by simpa using hv)
  exact hYZ.trans (hu X hX hΩ ha hb (fun v _ => hall v)).symm


end Langlands.KazhdanPatterson
