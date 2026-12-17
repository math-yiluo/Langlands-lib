import Langlands.Covering.KazhdanPatterson.KPTraceFinitePowerSum

/-! # Recovering the finite trace identity from a weighted sum -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Filter _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic Langlands.HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Langlands.JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open Langlands.QuotientIntegration (LeftQuotient rightTranslate)
open Langlands.TraceFormula (orbitalIntegral)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r' + 1) c)
  {V : Finset (HeightOneSpectrum (𝓞 K))} {u₀ u₁ : HeightOneSpectrum (𝓞 K)}

set_option quotPrecheck false
local notation "F" => fun v : V => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : V => GeneralLinear (r' + 1) ((F) v)
local notation "E" => fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
local notation "jMap" => fun v : V =>
  kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c C.hc C.ρ C.hJ C.s C.hs
namespace KPTraceCoverData
open scoped Classical
open CompletionPadic
variable [CompactSpace (AdeleQuotient K)]
  {W : V → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
  [∀ v : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : V, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : V, T2Space (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : V, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : V, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
private local instance (v : V) : MeasurableSpace ((G) v) := borel _
private local instance (v : V) : BorelSpace ((G) v) := ⟨rfl⟩
private local instance (v : V) : MeasurableSpace ((E) v) := borel _
private local instance (v : V) : BorelSpace ((E) v) := ⟨rfl⟩
private local instance (v : V) : MeasurableSpace ((F) v)ˣ := borel _
private local instance (v : V) : TotallyDisconnectedSpace ((G) v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _

/-- The conclusion of the spectral comparison with all exterior data fixed. -/
def FiniteTraceIdentity (e : ∀ v : Global.FinitePlace K,
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r') (u₀ u₁ : Global.FinitePlace K)
    (τ : ∀ v, Representation ℂ ((G) v) (W v)) (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v, ((F) v)ˣ →* ℂˣ)
    (μ : ∀ v, Measure ((G) v)) [∀ v, (μ v).IsHaarMeasure]
    (μt : ∀ v, Measure ((E) v)) [∀ v, (μt v).IsHaarMeasure]
    (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant _ _ ν), Prop := by
  let := C.topology
  intro ν hν
  exact ∃ q : ℂ, q ≠ 0 ∧
    -- The discrete automorphic representations of the cover lifting `π` outside `V`, with their
    -- local components at the places of `V`.
    ∃ (ι : Type) (Vi : ι → Submodule ℂ (Lp ℂ 2 ν)) (Wt : ι → V → Type)
      (_ : ∀ i v, AddCommGroup (Wt i v)) (_ : ∀ i v, Module ℂ (Wt i v))
      (τt : ∀ i (v : V),
        Representation ℂ (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension (Wt i v))
      (hτt : ∀ i v, IsAdmissible (τt i v)),
      (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (Vi i) ∧
        (∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S (Vi i)) ∧
        ∀ v : V, IsKPL2RightTranslationIsotypic ν hν (τt i v)
            (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c C.hc C.ρ C.hJ C.s C.hs) (Vi i) ∧
          (τt i v).IsIrreducible) ∧
      -- The identity for matching test functions at the places of `V`.
      ∀ (f : ∀ v : V, SchwartzBruhat
          (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion))
        (ft : ∀ v : V, SchwartzBruhat (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension),
        (∀ v : V, AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v.1)
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
          (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
          (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μZ v) (μZt v) (ω v) (f v) (ft v)) →
        -- Supercusp forms at `u₀`.
        (∀ v : V, v.1 = u₀ →
          IsGLSupercuspForm (f v) ∧
            IsCoverSupercuspForm (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ) (ft v)) →
        -- Orbital integrals vanishing off the elliptic set at `u₀` and `u₁`.
        (∀ v : V, (v.1 = u₀ ∨ v.1 = u₁) →
          HasVanishingNonEllipticOrbitalIntegrals (f v) ∧
          HasVanishingNonEllipticCoverOrbitalIntegrals (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ)
            (ft v)) →
        -- Vanishing on the singular set at `u₁`.
        (∀ v : V, v.1 = u₁ →
          (∀ g, ¬ IsRegularSemisimple g → f v g = 0) ∧
          ∀ g, ¬ IsRegularSemisimple (projection (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ) g) →
            ft v g = 0) →
        Summable (fun i => ∏ v : V, Character.distribution (μt v) (τt i v) (hτt i v) (ft v)) ∧
        ∏ v : V, Character.distribution (μ v) (τ v) (hτ v) (f v) =
          q * ∑' i, ∏ v : V, Character.distribution (μt v) (τt i v) (hτt i v) (ft v)

/-- Repeating each genuine subspace with its multiplicity gives an ordinary
sum over lifts with admissible local components. -/
theorem FinitePowerSum.comparison (hu : u₀ ≠ u₁)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r')
    (τ : ∀ v, Representation ℂ ((G) v) (W v)) (hτ : ∀ v, IsAdmissible (τ v))
    (hi : ∀ v, (τ v).IsIrreducible) (ω : ∀ v, ((F) v)ˣ →* ℂˣ)
    (μ : ∀ v, Measure ((G) v)) [∀ v, (μ v).IsHaarMeasure]
    (μt : ∀ v, Measure ((E) v)) [∀ v, (μt v).IsHaarMeasure]
    (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant _ _ ν), IsFiniteMeasure ν →
    (∀ v : V, IsHomeomorph (C.traceLocalEquiv v.val).symm) →
    ∀ {J : Type} (X : J → Submodule ℂ (Lp ℂ 2 ν)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (X i)) →
    (∀ i, ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S (X i)) →
    C.FinitePowerSum u₀ u₁ ω μZ μZt μt (fun f => ∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v)) hν X →
    C.FiniteTraceIdentity e S u₀ u₁ τ hτ ω μ μt μZ μZt hν := by
  let := C.topology
  intro ν hν hfin htop J X hX hlift h
  obtain ⟨q,m,hq,he⟩ := h
  obtain ⟨U,a,b,π,hπ,hmod,hcomp⟩ := C.comparison_of_isotypic hu m hq τ hτ hi ω ν hν hfin X hX
    htop μ μt μZ μZt (fun d hd => he ⟨d,hd⟩)
  refine ⟨q,hq,(Σ j, Fin (m j)),fun i => X i.1,fun i => U i.1,fun i => a i.1,fun i => b i.1,
    fun i => π i.1,fun i => hπ i.1,fun i => ⟨hX i.1,hlift i.1,hmod i.1⟩,?_⟩
  intro f ft hm hs hel hr
  exact hcomp (fun v => ⟨f v,ft v,hm v,hs v,hel v,hr v⟩)

end KPTraceCoverData
end Langlands.KazhdanPatterson
