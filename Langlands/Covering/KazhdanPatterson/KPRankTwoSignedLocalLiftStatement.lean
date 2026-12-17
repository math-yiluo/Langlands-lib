import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

/-- At twist zero an ordinary irreducible with a nonzero matched trace
agrees on every match with the linear side of a lift up to a fixed sign. -/
def KPRankTwoSignedLocalLiftStatement : Prop :=
  KPMetaplecticCorrespondenceStatement →
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    ∀ (_hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹),
    ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
      (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    ∀ (_hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y),
    let K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    letI : MeasurableSpace (GeneralLinear 2 F) := borel _
    haveI : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure]
      (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear 2 F) W)
      (_hi : π.IsIrreducible) (ha : IsAdmissible π),
      (∃ (k : SchwartzBruhat G.Extension) (f : SchwartzBruhat (GeneralLinear 2 F)),
        (∀ a x, k (inl G a * x) = (ε.val a : ℂ)⁻¹ * k x) ∧
        KPStarOrbitalMatch hn K H 0 f k ∧ Character.distribution μ π ha f ≠ 0) →
      ∃ (L : KPGenuineSmoothRep.{0,0} G D.topology ε)
        (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (ξ : Representation ℂ (GeneralLinear 2 F) U)
        (hξ : IsAdmissible ξ) (w : ℂ),
        IsKPCharacterLift hn K H 0 D ε L.obj.representation ξ ∧ (w = 1 ∨ w = -1) ∧
        ∀ (k : SchwartzBruhat G.Extension) (f : SchwartzBruhat (GeneralLinear 2 F)),
          (∀ a x, k (inl G a * x) = (ε.val a : ℂ)⁻¹ * k x) →
          KPStarOrbitalMatch hn K H 0 f k →
          Character.distribution μ π ha f = w * Character.distribution μ ξ hξ f

end Langlands.KazhdanPatterson
