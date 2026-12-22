import Langlands.Global.GeneralLinearResidualDatumCommonClass
import Langlands.Global.GeneralLinearResidualEqualRanks

/-! # A single cuspidal class up to norm twists for residual inducing data -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour (sourceLabels)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

open private twist_common_class from Langlands.Global.GeneralLinearResidualDatumIntervalBound

/-- Each block comes from a single split-centre-trivial cuspidal realization
by twisting by some complex power of the determinant norm. -/
def HasCommonNormTwists (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {k : ℕ} (n : Fin k → ℕ) (V : ∀ i, CuspidalOperatorRealization F (n i)) : Prop :=
  ∃ (r : ℕ) (T : CuspidalOperatorRealization F r), IsTrivialOnSplitCentre T ∧
    ∀ i, ∃ z : ℂ, (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) =
      ⟨r, (T.heckeDeterminantTwist (HeckeCharacter.normPower F z)).isoClass⟩

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a : ℕ}
variable {k : ℕ} {n : Fin k → ℕ} {V : ∀ i, CuspidalOperatorRealization F (n i)}

theorem HasResidualSpehShape.commonNormTwists (h : HasResidualSpehShape F n V) :
    HasCommonNormTwists F n V := by
  obtain ⟨m, r, T, _, hT, he⟩ := h
  refine ⟨r, T, hT, fun l => ?_⟩
  have hm : (⟨n l, (V l).isoClass⟩ : PositiveRankCuspidalClass F) ∈
      Finset.univ.val.map (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) :=
    Multiset.mem_map.mpr ⟨l, by simp, rfl⟩
  rw [he] at hm
  obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp hm
  exact ⟨((m : ℂ) + 1) / 2 - ((p : ℕ) + 1 : ℂ), hp.symm⟩

theorem HasEqualRankPacketSupport.commonNormTwists (h : HasEqualRankPacketSupport a n V) :
    HasCommonNormTwists F n V := by
  obtain ⟨b, d, hd, S, Q, φ, s, hb, _, _, _, hev, e, he⟩ := h
  let l : Fin b := ⟨0, by omega⟩
  have hc := hev.common
  obtain ⟨hS, _⟩ := hev
  refine ⟨d l, S l, hS l, fun i => ⟨s (e i), (he i).trans ?_⟩⟩
  exact twist_common_class F (S (e i)) (S l) (HeckeCharacter.normPower F (s (e i))) (hc _ _)

local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
variable {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F))))}
    {U : IrreducibleOperatorSubquotient F a} {hn : ∑ i, (n i + 1) = a + 1}

/-- The finite induced constituent of a noncuspidal discrete summand has only
one underlying cuspidal class after removing determinant norm twists. -/
theorem residual_inducing_common_norm_twists {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    (hres : ¬ W ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hGL)
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    : HasCommonNormTwists F n V :=
  (speh_or_equalRankPacketSupport hj hW hres R hR hU).elim
    HasResidualSpehShape.commonNormTwists HasEqualRankPacketSupport.commonNormTwists

end Langlands.Global.GeneralLinearResidual
