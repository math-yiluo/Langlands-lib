import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalTransfer

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.HarmonicAnalysis KTheory
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

open Filter
open scoped _root_.Topology

/-- Half the trace and one quarter the discriminant of the characteristic polynomial. -/
def kpRankTwoParameters {F : Type} [Field F] (x : GeneralLinear 2 F) : F × F :=
  let a := x.val.trace / 2
  (a, a ^ 2 - x.val.det)

/-- The upper right entry of the power of the companion representative. -/
def kpRankTwoSlope {F : Type} [Field F] (n : ℕ) (p : F × F) : F :=
  ((!![p.1, 1; p.2, p.1] : Matrix (Fin 2) (Fin 2) F) ^ n) 0 1

/-- A single linear test matches on a neighborhood of each specified invariant pair.
Only the center of the neighborhood is required to satisfy `P`. -/
def KPRankTwoTransferOn (P : ∀ (F : Type) [Field F], ℕ → F × F → Prop) : Prop :=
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
    ∀ p : F × F, p.1 ^ 2 - p.2 ≠ 0 → P F n p →
    ∃ f : SchwartzBruhat (GeneralLinear 2 F), ∀ᶠ q in 𝓝 p,
      ∀ x : GeneralLinear 2 F, kpRankTwoParameters x = q →
        JacquetLanglands.IsRegularSemisimple (x ^ n) →
          KPHeckeIntegralIdentity G f
            (fun y => (n : ℂ)⁻¹ * ∑ᶠ z : rootsOfUnity n F, (ε.val z : ℂ) * ft (inl G z * y))
            x (kpTwistedStarMap hn K H 0 x)

/-- Transfer where the power is affine in the matrix with nonzero slope, including repeated roots. -/
def KPRankTwoAffineTransferStatement : Prop :=
  KPRankTwoTransferOn fun _ _ n p => p.2 = 0 ∨ kpRankTwoSlope n p ≠ 0

end Langlands.KazhdanPatterson
