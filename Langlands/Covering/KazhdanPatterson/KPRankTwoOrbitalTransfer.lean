import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalMatching

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.HarmonicAnalysis KTheory
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

/-- Transfer of orbital integrals on the full groups, independently of any
representation or character lift. -/
def KPRankTwoOrbitalTransferStatement : Prop :=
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
  ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_t2Space F 2
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∀ ft : SchwartzBruhat G.Extension,
    ∃ f : SchwartzBruhat (GeneralLinear 2 F), KPRankTwoMatching hn K H ε f ft

end Langlands.KazhdanPatterson
