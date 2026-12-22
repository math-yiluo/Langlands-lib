import Langlands.Global.GeneralLinearResidualFourBlocks
import Langlands.Global.GeneralLinearResidualHigherSupport

/-! # Two pairs of determinant twists in the four-block residual problem -/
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

/-- A pair of length-two strings centred at opposite real parameters. -/
def pairedExponents (t : ℝ) : Fin 4 → ℂ :=
  ![(t : ℂ) + 1 / 2, (t : ℂ) - 1 / 2, -(t : ℂ) + 1 / 2, -(t : ℂ) - 1 / 2]

theorem HasFourBlockPattern.paired {s : Fin 4 → ℂ} (h : HasFourBlockPattern s) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ∃ p : Equiv.Perm (Fin 4), ∀ i, s i = pairedExponents t (p i) := by
  rcases h with rfl | ⟨r,hr,hr',rfl⟩
  · refine ⟨0, by simp, Equiv.swap 1 2, fun i => ?_⟩
    fin_cases i <;> simp [pairedExponents, Equiv.swap_apply_def]
  · refine ⟨r - 1 / 2, ⟨by linarith, by linarith⟩, Equiv.refl _, fun i => ?_⟩
    fin_cases i <;> simp [pairedExponents] <;> ring

/-- Up to reordering, the four inducing classes are obtained from the same
cuspidal realization by the four powers in `pairedExponents t` for `0 ≤ t ≤ 1/2`. -/
def HasPairedFourTwists (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (n : Fin 4 → ℕ) (V : ∀ i, CuspidalOperatorRealization F (n i)) : Prop :=
  ∃ (r : ℕ) (T : CuspidalOperatorRealization F r), IsTrivialOnSplitCentre T ∧
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ ∃ p : Equiv.Perm (Fin 4), ∀ i,
      (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) =
        ⟨r, (T.heckeDeterminantTwist (HeckeCharacter.normPower F (pairedExponents t (p i)))).isoClass⟩

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a : ℕ}
variable {n : Fin 4 → ℕ} {V : ∀ i, CuspidalOperatorRealization F (n i)}

theorem HasEqualRankPacketSupport.pairedFourTwists (h : HasEqualRankPacketSupport a n V)
    (hns : ¬ HasResidualSpehShape F n V) : HasPairedFourTwists F n V := by
  obtain ⟨b,d,hd,S,_,φ,s,_,_,_,_,hev,e,he⟩ := h
  have hb : b = 4 := by simpa using Fintype.card_congr e.symm
  subst b
  have hn : ¬ HasResidualSpehShape F d (datumNormTwists F S s) :=
    fun hs => hns (speh_of_class_equiv e he hs)
  obtain ⟨t,ht,p,hp⟩ := (hev.four_pattern hn).paired
  have hc := hev.common
  obtain ⟨hS, _⟩ := hev
  refine ⟨d 0, S 0, hS 0, t, ht, e.trans p, fun i => (he i).trans ?_⟩
  rw [Equiv.trans_apply, ← hp]
  exact twist_common_class F (S (e i)) (S 0) (HeckeCharacter.normPower F (s (e i))) (hc _ _)

local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
variable {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F))))}
    {U : IrreducibleOperatorSubquotient F a} {hn : ∑ i, (n i + 1) = a + 1}

/-- In four blocks, failure of Speh shape forces two length-two strings. -/
theorem residual_speh_or_paired_four_twists {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    (hres : ¬ W ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hGL)
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    : HasResidualSpehShape F n V ∨ HasPairedFourTwists F n V := by
  by_cases hs : HasResidualSpehShape F n V
  · exact Or.inl hs
  exact Or.inr (((speh_or_equalRankPacketSupport hj hW hres R hR hU).resolve_left hs).pairedFourTwists hs)

end Langlands.Global.GeneralLinearResidual
