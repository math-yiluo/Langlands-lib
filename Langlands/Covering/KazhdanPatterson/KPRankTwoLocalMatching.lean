import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralStatement
import Langlands.Representation.Character.Basic

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.HarmonicAnalysis KTheory
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

/-- Compare orbital integrals after projection of the covering test to its
anti-genuine part. -/
def KPRankTwoMatching {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (f : GeneralLinear 2 F → ℂ)
    (ft : (K.pointwiseMul (determinantTwist H 0)).Extension → ℂ) : Prop :=
  let G := K.pointwiseMul (determinantTwist H 0)
  ∀ x : GeneralLinear 2 F, JacquetLanglands.IsRegularSemisimple (x ^ n) →
    KPHeckeIntegralIdentity G f
      (fun y => (n : ℂ)⁻¹ * ∑ᶠ z : rootsOfUnity n F, (ε.val z : ℂ) * ft (inl G z * y))
      x (kpTwistedStarMap hn K H 0 x)

/-- Transfer a covering test and compare the two traces, allowing for arbitrary
Haar normalizations on the two groups. -/
def KPRankTwoLocalMatchingStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (_heven : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    H = (hilbertNormResiduePairing hζ)⁻¹ →
  ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    (∀ α a b, ψ (typeASteinbergDefect α a b) = H⁻¹ a b) →
  let K := steinbergKPCocycle hc ψ n hn hA H 0
  let G := K.pointwiseMul (determinantTwist H 0)
  ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (W Wt : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup Wt] [Module ℂ Wt]
    (τ : Representation ℂ (GeneralLinear 2 F) W) (τt : Representation ℂ G.Extension Wt),
    IsKPCharacterLift hn K H 0 D ε τt τ →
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
  ∀ (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure] (μt : Measure G.Extension)
    [μt.IsHaarMeasure] (h : IsAdmissible τ) (ht : IsAdmissible τt),
  ∃ d : ℂ, d ≠ 0 ∧ ∀ ft : SchwartzBruhat G.Extension,
    ∃ f : SchwartzBruhat (GeneralLinear 2 F), KPRankTwoMatching hn K H ε f ft ∧
      Character.distribution μ τ h f = d * Character.distribution μt τt ht ft

end Langlands.KazhdanPatterson
