import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalStarValue

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory GeneralLinear.Iwasawa
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

/-- A nonzero matched trace on the entire rank-two principal series forces
both inducing characters to be trivial on the roots of unity. -/
def KPRankTwoMatchedPrincipalStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
    (∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u) →
    let σ := K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    letI : MeasurableSpace (GeneralLinear 2 F) := borel _
    haveI : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure]
      (χ : Fin 2 → Fˣ →* ℂˣ) (hχ : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
      (k : SchwartzBruhat σ.Extension) (f : SchwartzBruhat (GeneralLinear 2 F)),
      (∀ a x, k (inl σ a * x) = (ε.val a : ℂ)⁻¹ * k x) →
      KPStarOrbitalMatch hn K H 0 f k →
      Character.distribution μ (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ hχ) f ≠ 0 →
      ∀ i, ∀ z : rootsOfUnity n F, χ i z.val = 1

end Langlands.KazhdanPatterson
