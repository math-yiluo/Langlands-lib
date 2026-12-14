import Langlands.Covering.KazhdanPatterson.KPTraceScalarRestriction
import Langlands.Covering.KazhdanPatterson.KPTraceCommonCenter

/-! # Summable comparisons with prescribed covering central character -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open Classification (HasScalarCharacter)
open Subgroup (center)

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1500000 in
/-- A summable comparison on all matching pairs gives one on determinant-power
support in any prescribed compatible genuine central character. -/
def KPTraceCentralFamilyStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ), 0 < r → ∀ (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    let G := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    (∀ a b, H b a = (H a b)⁻¹) → (∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a) →
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ωt : center G.Extension →* ℂˣ),
    (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.t2Space F
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    let Q := G.Extension ⧸ center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ [MeasurableSpace G.Extension] [BorelSpace G.Extension] [MeasurableSpace Fˣ]
      (ν : Measure G.Extension) [ν.IsHaarMeasure] (μZ : Measure Fˣ)
      (νZ : Measure (center G.Extension)) [νZ.IsHaarMeasure] (ω : Fˣ →* ℂˣ),
    (∀ a, ωt ⟨_, scalarPowerLift_mem_center G n hA a⟩ = ω a) →
    (∀ a, ‖(ω a : ℂ)‖ = 1) →
    ∀ (L : SchwartzBruhat (GeneralLinear r F) → ℂ) {ι : Type} {V : ι → Type}
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ G.Extension (V i)) (hρ : ∀ i, IsAdmissible (ρ i)) (m : ι → ℂ),
    (∀ i, (ρ i).IsIrreducible ∧ IsUnitarizable (ρ i) ∧
      ∀ a z, ρ i (inl G a) z = (ε.val a : ℂ) • z) →
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat G.Extension),
      AreKPCentralAverageMatching hn K H c ε μZ νZ ω f ft →
      Summable (fun i => m i * Character.distribution ν (ρ i) (hρ i) ft) ∧
      L f = ∑' i, m i * Character.distribution ν (ρ i) (hρ i) ft) →
    ∃ (s : Set ι) (τ : ∀ i : s, Representation ℂ G.Extension (V i.val))
      (hτ : ∀ i, IsAdmissible (τ i)),
      (∀ i, (τ i).IsIrreducible ∧ IsUnitarizable (τ i) ∧
        HasScalarCharacter (τ i) (center G.Extension).subtype ωt ∧
        (∀ a z, τ i (inl G a) z = (ε.val a : ℂ) • z) ∧
        (∀ μ : Measure Q, ∀ [μ.IsHaarMeasure], IsSquareIntegrableModCenter (ρ i.val) μ →
          IsSquareIntegrableModCenter (τ i) μ) ∧
        ∀ ft : SchwartzBruhat G.Extension, (∀ g, ft g ≠ 0 → g ∈ determinantPowerPreimage G n) →
          Character.distribution ν (τ i) (hτ i) ft = Character.distribution ν (ρ i.val) (hρ i.val) ft) ∧
      ∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat G.Extension),
        (∀ g, ft g ≠ 0 → g ∈ determinantPowerPreimage G n) →
        AreKPCentralAverageMatching hn K H c ε μZ νZ ω f ft →
        Summable (fun i : s => m i.val * Character.distribution ν (τ i) (hτ i) ft) ∧
        L f = ∑' i : s, m i.val * Character.distribution ν (τ i) (hτ i) ft

set_option maxHeartbeats 1500000 in
theorem kpTraceCentralFamily : KPTraceCentralFamilyStatement := by
  intro F _ _ _ _ r hr n _ hn hA K H c G hG hsk hrAd D ε ωt hε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace (G.Extension ⧸ center G.Extension) := borel _
  have : BorelSpace (G.Extension ⧸ center G.Extension) := ⟨rfl⟩
  dsimp only
  intro _ _ _ ν _ μZ νZ _ ω hcomp hu L ι V _ _ ρ hρ m hi htr
  obtain ⟨s, hpow, he⟩ := kpTraceScalarRestriction hn K H c ε ν μZ νZ ω hu L ρ hρ m
    (fun i => ⟨(hi i).1, (hi i).2.1⟩) htr
  choose τ hτ hirr hcentral hgen hunit hsq hdist using fun i : s =>
    kpTraceCommonCenter F r hr n hn hA K H c hG hsk hrAd D ε ωt hε (ρ i.val) (hρ i.val)
      (hi i.val).1 (hi i.val).2.2 (fun z v => by rw [hcomp]; exact hpow i.val i.property z v)
  refine ⟨s, τ, hτ, fun i => ⟨hirr i, hunit i (hi i.val).2.1, hcentral i, hgen i,
    hsq i, hdist i ν⟩, ?_⟩
  intro f ft hs hm
  have h (i : s) := hdist i ν ft hs
  simp only [h]
  exact he f ft hm

end Langlands.KazhdanPatterson
