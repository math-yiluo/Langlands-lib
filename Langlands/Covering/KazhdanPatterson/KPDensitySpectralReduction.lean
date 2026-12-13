import Langlands.Covering.KazhdanPatterson.KPGeometricDensity
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Representation.Smooth.Schur.Proof

/-! # Reduction of Kazhdan density to detection by tempered traces -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis
open NormalizedTwoCocycle.Extension (inl projection)
open HarmonicAnalysis.Distribution (IsAntiGenuine)

attribute [local instance] trivialCoefficientAction

section Traces

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsHaarMeasure]

/-- A nonzero irreducible trace on an anti-genuine test forces the corresponding
scalar action on the representation. -/
theorem genuine_of_distribution_ne_zero {A : Type*} [Group A] (ι : A →* E)
    (hc : ι.range ≤ Subgroup.center E) (ε : A →* ℂˣ) (f : SchwartzBruhat E)
    (hf : IsAntiGenuine ι ε f) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ E W) (hπ : IsAdmissible π) (hi : π.IsIrreducible)
    (hne : Character.distribution μ π hπ f ≠ 0) :
    ∀ (a : A) (w : W), π (ι a) w = (ε a : ℂ) • w := by
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter π hπ hi
  intro a w
  let z : Subgroup.center E := ⟨ι a, hc ⟨a, rfl⟩⟩
  have he : Hecke.TestFunction.leftTranslate (ι a) f = (ε a : ℂ) • f := by
    ext x
    rw [Hecke.TestFunction.leftTranslate_apply, ← map_inv, hf, map_inv, inv_inv]
    rfl
  have h := BaseChange.distribution_leftTranslate_of_scalar μ π hπ (ι a) (χ z) (hχ z) f
  rw [he, map_smul, smul_eq_mul] at h
  exact (hχ z w).trans (congrArg (· • w) (mul_right_cancel₀ hne h).symm)

end Traces

/-- Trace vanishing on all irreducible admissible representations tempered
modulo the center, with the Borel structure on the central quotient. -/
def KPTemperedTraceVanishing {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsHaarMeasure]
    (f : SchwartzBruhat E) : Prop :=
  let Q := E ⧸ Subgroup.center E
  letI : MeasurableSpace Q := borel Q
  haveI : BorelSpace Q := ⟨rfl⟩
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ E W)
    (hπ : IsAdmissible π), π.IsIrreducible →
      (∀ (μZ : Measure Q) [μZ.IsHaarMeasure], IsTemperedModCenter π μZ) →
        Character.distribution μ π hπ f = 0

/-- It suffices to detect good regular orbital integrals of anti-genuine tests
by irreducible tempered characters, with no central action constraint on the characters. -/
theorem kpKazhdanDensity_of_temperedOrbital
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
          IsAntiGenuine (inl G) ε.val f → KPTemperedTraceVanishing μ f →
            KPGoodRegularOrbitalVanishing (projection G) μ f) :
    KPKazhdanDensityStatement := by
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
  let Q := G.Extension ⧸ Subgroup.center G.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  intro Q₀ P μ _ f hf
  tfae_have 1 ↔ 2 := kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing G D ε hr hn μ f hf
  tfae_have 1 → 3 := by
    intro hspan W _ _ π hπ _ _
    exact kpCharacter_eq_zero_of_mem_conjugationDifferenceSpan G D hn μ
      (fun t => IsAntiGenuine (inl G) ε.val t) f hspan W π hπ
  tfae_have 3 → 4 := fun hπ W _ _ π ha hi hg _ => hπ W π ha hi hg
  tfae_have 4 → 2 := by
    intro ht
    apply h F n hζ hn hA H hH r hr c hc ψ hψ D ε μ f hf
    intro W _ _ π ha hi htemp
    by_contra hne
    have hcentral : (inl G).range ≤ Subgroup.center G.Extension := by
      rintro _ ⟨a, rfl⟩
      exact G.inl_mem_center a
    exact hne (ht W π ha hi (genuine_of_distribution_ne_zero μ (inl G) hcentral ε.val f hf π ha hi hne) htemp)
  tfae_finish

end Langlands.KazhdanPatterson
