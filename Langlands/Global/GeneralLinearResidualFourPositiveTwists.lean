import Langlands.Global.GeneralLinearResidualDatumLastStart
import Langlands.Global.GeneralLinearResidualFourTwists

/-! # Strict separation of the two possible centres in four blocks -/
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

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a : ℕ}
namespace HasDatumPacketEvaluation
variable {d : Fin 4 → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ} {s : Fin 4 → ℂ}
    (H : HasDatumPacketEvaluation d hd S φ s)
    (hn : ¬ HasResidualSpehShape F d (datumNormTwists F S s))
include H hn

/-- The packet order itself places the string of positive centre first. -/
theorem four_positive : ∃ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ s = pairedExponents t := by
  rcases H.four_pattern hn with he | ⟨r,hr,hr',rfl⟩
  · have hu : BoundsUnitStarts (sourceLabels S) s 1 := by
      rintro ⟨i,j⟩ hp
      obtain ⟨hij,_,hgap⟩ : i < j ∧ _ ∧ s i - s j = 1 := mem_matchedUnitPairs.mp hp
      change i ≤ 1
      by_contra! hi
      have hai : i = 2 := by omega
      have haj : j = 3 := by omega
      rw [he, hai, haj] at hgap
      norm_num at hgap
    have h := H.strict_of_boundsUnitStarts 1 ⟨0,by decide⟩ hu
    rw [he] at h
    norm_num at h
  · refine ⟨r - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    funext i
    fin_cases i <;> simp [pairedExponents] <;> ring

/-- In the antitone chamber, only the endpoint with two central zeros
can remain outside the full string. -/
theorem four_ordered (ho : Antitone (fun i => (s i).re)) : s = ![1,0,0,-1] := by
  obtain ⟨t,ht,rfl⟩ := H.four_positive hn
  have h := ho (show (1 : Fin 4) ≤ 2 by decide)
  norm_num [pairedExponents] at h
  have he : t = 1 / 2 := by linarith [ht.2]
  rw [he]
  funext i
  fin_cases i <;> norm_num [pairedExponents]

end HasDatumPacketEvaluation

/-- Two length-two strings of twists about strictly separated centres. -/
def HasPositivePairedFourTwists (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (n : Fin 4 → ℕ) (V : ∀ i, CuspidalOperatorRealization F (n i)) : Prop :=
  ∃ (r : ℕ) (T : CuspidalOperatorRealization F r), IsTrivialOnSplitCentre T ∧
    ∃ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ ∃ p : Equiv.Perm (Fin 4), ∀ i,
      (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) =
        ⟨r, (T.heckeDeterminantTwist (HeckeCharacter.normPower F (pairedExponents t (p i)))).isoClass⟩

variable {n : Fin 4 → ℕ} {V : ∀ i, CuspidalOperatorRealization F (n i)}

theorem HasEqualRankPacketSupport.positivePairedFourTwists (h : HasEqualRankPacketSupport a n V)
    (hns : ¬ HasResidualSpehShape F n V) : HasPositivePairedFourTwists F n V := by
  obtain ⟨b,d,hd,S,_,φ,s,_,_,_,_,hev,e,he⟩ := h
  have hb : b = 4 := by simpa using Fintype.card_congr e.symm
  subst b
  have hn : ¬ HasResidualSpehShape F d (datumNormTwists F S s) :=
    fun hs => hns (speh_of_class_equiv e he hs)
  obtain ⟨t,ht,hp⟩ := hev.four_positive hn
  have hc := hev.common
  obtain ⟨hS, _⟩ := hev
  refine ⟨d 0, S 0, hS 0, t, ht, e, fun i => (he i).trans ?_⟩
  rw [← hp]
  exact twist_common_class F (S (e i)) (S 0) (HeckeCharacter.normPower F (s (e i))) (hc _ _)

local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
variable {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F))))}
    {U : IrreducibleOperatorSubquotient F a} {hn : ∑ i, (n i + 1) = a + 1}


/-- For four inducing blocks, either there is Speh shape or the two
length-two strings have real centres `t` and `-t` with `0 < t ≤ 1/2`. -/
theorem residual_speh_or_positive_paired_four_twists {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    (hres : ¬ W ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hGL)
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    : HasResidualSpehShape F n V ∨ HasPositivePairedFourTwists F n V := by
  by_cases hs : HasResidualSpehShape F n V
  · exact Or.inl hs
  exact Or.inr (((speh_or_equalRankPacketSupport hj hW hres R hR hU).resolve_left hs).positivePairedFourTwists hs)

end Langlands.Global.GeneralLinearResidual
