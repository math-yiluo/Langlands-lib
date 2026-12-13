import Langlands.Covering.KazhdanPatterson.KPGenuineTraceVanishing
import Langlands.Covering.KazhdanPatterson.KPSteinbergFamilyExtension

/-! # Reduction of Kazhdan density to detection by all admissible traces -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis
open NormalizedTwoCocycle.Extension (inl projection)
open HarmonicAnalysis.Distribution (IsAntiGenuine)

attribute [local instance] trivialCoefficientAction

section Traces

/-- Vanishing on every admissible representation, with no central character,
irreducibility or finite length constraint. -/
def KPAllTraceVanishing {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsHaarMeasure]
    (f : SchwartzBruhat E) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ E W)
    (ha : IsAdmissible π), Character.distribution μ π ha f = 0

/-- An irreducible detecting an anti-genuine test is genuine. Thus genuine trace
vanishing rules out detection even by arbitrary admissible representations. -/
theorem KPGenuineTraceVanishing.all {E A : Type} [Group E] [CommGroup A]
    [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
    [TotallyDisconnectedSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι : A →* E} {ε : FaithfulCoefficientCharacter A} {μ : Measure E} [μ.IsHaarMeasure]
    {f : SchwartzBruhat E} (h : KPGenuineTraceVanishing ι ε μ f)
    (hc : ι.range ≤ Subgroup.center E) (hf : IsAntiGenuine ι ε.val f) :
    KPAllTraceVanishing μ f := by
  intro W _ _ π ha
  by_contra hne
  obtain ⟨X, hx, hi, -, hn⟩ := Character.exists_irreducible_subquotient_distribution_ne_zero
    μ f (SmoothRep.of π ha.1) ha hne
  have hg := genuine_of_distribution_ne_zero μ ι hc ε.val f hf X.representation hx hi hn
  exact hn (h ⟨X, hg⟩ hi hx)

end Traces

set_option maxHeartbeats 2000000 in
/-- Extend the prescribed data to an all-ranks family and apply the genuine
trace theorem in the original rank. -/
theorem KPTemperedTraceVanishing.all :
      ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
        [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
        (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
        (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
        ∀ r : ℕ, 0 < r →
        ∀ (c : ℤ)
          (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
          (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
        (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
        let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
          (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
        ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
        letI := D.topology
        haveI := D.isTopologicalGroup
        haveI := LocalFieldTopology.t2Space F
        haveI := LocalFieldTopology.generalLinear_t2Space F r
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
        haveI := D.t2Space
        haveI := D.locallyCompactSpace
        haveI := D.totallyDisconnectedSpace
        letI : MeasurableSpace G.Extension := borel G.Extension
        haveI : BorelSpace G.Extension := ⟨rfl⟩
        ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat G.Extension),
          IsAntiGenuine (inl G) ε.val f → KPTemperedTraceVanishing μ f →
            KPAllTraceVanishing μ f := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc₀ ψ₀ hψ₀
  dsimp only
  intro D₀ ε
  obtain ⟨hc, ψ, hψ, D, he, hD⟩ := exists_kpSteinbergFamily_extending hζ hn hA hH c hc₀ ψ₀ hψ₀ D₀
  subst ψ₀
  have heD := eq_of_heq hD
  subst D₀
  let G := (steinbergKPCocycle (hc r) (ψ r) n hn hA H 0).pointwiseMul (determinantTwist H c)
  let := (D r).topology
  have := (D r).isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel _
  let : BorelSpace G.Extension := ⟨rfl⟩
  intro μ _ f hf ht
  have hg := KPTemperedTraceVanishing.genuineFamily F n hζ hn hA H hH c hc ψ hψ D ε r hr μ f ht
  refine hg.all ?_ hf
  rintro _ ⟨z, rfl⟩
  exact G.inl_mem_center z

/-- It suffices to show that all admissible traces detect good regular orbital integrals. -/
theorem kpKazhdanDensity_of_allTraceOrbital
    (h :
      ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
        [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
        (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
        (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
        ∀ r : ℕ, 0 < r →
        ∀ (c : ℤ)
          (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
          (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
        (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
        let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
          (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
        ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
        letI := D.topology
        haveI := D.isTopologicalGroup
        haveI := LocalFieldTopology.t2Space F
        haveI := LocalFieldTopology.generalLinear_t2Space F r
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
        haveI := D.t2Space
        haveI := D.locallyCompactSpace
        haveI := D.totallyDisconnectedSpace
        letI : MeasurableSpace G.Extension := borel G.Extension
        haveI : BorelSpace G.Extension := ⟨rfl⟩
        ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat G.Extension),
          IsAntiGenuine (inl G) ε.val f → KPAllTraceVanishing μ f →
            KPGoodRegularOrbitalVanishing (projection G) μ f) :
    KPKazhdanDensityStatement := by
  apply kpKazhdanDensity_of_temperedOrbital
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel _
  let : BorelSpace G.Extension := ⟨rfl⟩
  intro μ _ f hf ht
  exact h F n hζ hn hA H hH r hr c hc ψ hψ D ε μ f hf
    (KPTemperedTraceVanishing.all F n hζ hn hA H hH r hr c hc ψ hψ D ε μ f hf ht)

end Langlands.KazhdanPatterson
