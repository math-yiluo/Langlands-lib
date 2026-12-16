import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory
open NormalizedTwoCocycle.Extension (projection inl)
open scoped NNReal
attribute [local instance] trivialCoefficientAction

/-- At twist zero and in rank two, a test with the inverse coefficient action
admits an orbital match. Every such match gives simultaneous normalized traces
for all character lifts, in either parity of the covering degree. -/
def KPRankTwoNormalizedTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F), H = (hilbertNormResiduePairing hζ)⁻¹ →
  ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    (∀ α a b, ψ (typeASteinbergDefect α a b) = H⁻¹ a b) →
  let K := steinbergKPCocycle hc ψ n hn hA H 0
  let G := K.pointwiseMul (determinantTwist H 0)
  ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace (GeneralLinear 2 F) := borel _
    haveI : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel _
    haveI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ ft : SchwartzBruhat G.Extension, (∀ a y, ft (inl G a * y) = (ε.val a : ℂ)⁻¹ * ft y) →
      (∃ f : SchwartzBruhat (GeneralLinear 2 F), KPStarOrbitalMatch hn K H 0 f ft) ∧
      ∀ f : SchwartzBruhat (GeneralLinear 2 F), KPStarOrbitalMatch hn K H 0 f ft →
      ∀ (ν : Measure G.Extension) [ν.IsHaarMeasure] (μ : Measure (GeneralLinear 2 F))
        [μ.IsHaarMeasure] (s : ℝ≥0), ν.map (projection G) = s • μ →
      ∀ {Wt W : Type} [AddCommGroup Wt] [Module ℂ Wt] [AddCommGroup W] [Module ℂ W]
        {τt : Representation ℂ G.Extension Wt} {τ : Representation ℂ (GeneralLinear 2 F) W},
        IsKPCharacterLift hn K H 0 D ε τt τ → ∀ (ht : IsAdmissible τt) (h : IsAdmissible τ),
        Character.distribution ν τt ht ft =
          Character.distribution μ τ h (kpMatchedTraceScale F 2 n 0 s • f)

end Langlands.KazhdanPatterson
