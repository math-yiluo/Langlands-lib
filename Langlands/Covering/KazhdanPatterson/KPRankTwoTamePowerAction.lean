import Langlands.Covering.KazhdanPatterson.KPRankTwoSphericalEmbedding
import Langlands.Covering.KazhdanPatterson.KPRankTwoSatakeMoments
import Langlands.Covering.KazhdanPatterson.KPCoverStandardTest

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1500000 in
/-- The normalized power double cosets on a spherical subrepresentation of
rank-two genuine principal series, including reducible inductions. -/
def KPRankTwoTamePowerActionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty), LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
  ∀ (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
  ∀ (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (D : LocalSplitData (projection σ)) (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε) (P : KPPrincipalSeriesCharacter σ D ε),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI : TotallyDisconnectedSpace σ.Extension := by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
      exact D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    let U := kpLiftOpenSubgroup σ D
    let hU := isCompact_kpLiftOpenSubgroup hD
    let T := LocalFieldData.ofInstances F
    let z := P.rankTwoSphericalPair H hσ hA
    L.obj.IsIrreducible → IsAdmissible L.obj.representation →
    fixedVectors L.obj.representation U.toSubgroup ≠ ⊥ →
    SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj →
    (IsUnitarizable L.obj.representation → Hermitian z) ∧
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure],
      let f := kpCoverStandardTest σ μ U hU T.uniformizerUnit
      ∀ x : fixedVectors L.obj.representation U.toSubgroup,
        Hecke.cornerAction μ L.obj.representation L.obj.isSmooth U hU (f 1) x =
          ((Real.sqrt T.residueCardinality : ℂ) * RankTwoMoments.trace z) • x ∧
        Hecke.cornerAction μ L.obj.representation L.obj.isSmooth U hU (f 2) x = det z • x

end Langlands.KazhdanPatterson
