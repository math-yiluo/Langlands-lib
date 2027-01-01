import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinarySmoothCutoffStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinarySmoothFactors
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryFiniteSplit
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSmoothProof
import Langlands.Covering.KazhdanPatterson.KPJointSpectralCorrection

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported _root_.Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.GroupScheme.RealTorusSpace

variable (F : Type) [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
attribute [local irreducible] IsTraceClass operatorTrace
local notation "dg" => (Measure.haar : Measure H)

private theorem line_sum {I W : Type} (s : Finset I)
    {t : I → List (W × ℕ × ℤ) → ℂ} (h : ∀ i, LineTrace (t i)) :
    LineTrace (fun l => ∑ i ∈ s, t i l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LineTrace.zero
  | insert i s his ih =>
    simpa only [Finset.sum_insert his, Pi.zero_apply, zero_sub, sub_neg_eq_add] using
      ((h i).sub (LineTrace.zero.sub ih))

/-- A finite sum of line asymptotics still has one common family of line densities. -/
theorem LineAsymptotic.finsetSum {I W : Type} (s : Finset I)
    (J : I → ℝ → List (W × ℕ × ℤ) → ℂ) (h : ∀ i, LineAsymptotic atTop id (J i)) :
    LineAsymptotic atTop id (fun R l => ∑ i ∈ s, J i R l) := by
  choose t ht hh using h
  refine ⟨_,line_sum s ht, fun l => ?_⟩
  choose a ha using (fun i => hh i l)
  refine ⟨∑ i ∈ s, a i, ?_⟩
  simpa only [Finset.mul_sum, Finset.sum_sub_distrib] using tendsto_finsetSum s (fun i _ => ha i)

set_option maxHeartbeats 6100000 in
private theorem smoothCutoff : OrdinarySmoothCutoff F := by
  obtain ⟨K,hK₀,hρ,hk,hm,hc,ht,h⟩ := kpRankTwoBorelSmooth F
  let C := canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀)
  refine ⟨K,hK₀,hρ,hk,hm,hc,ht,?_⟩
  intro V W Words f hf hV B a hB
  obtain ⟨n,u,v,hfactors,hprod⟩ := ordinaryAction_smoothFactors hf hV a
  choose U _ hU he using fun i => h V (u i) (hfactors i).1 (hfactors i).2.1
  let J := fun (i : Fin n) (R : ℝ) (l : Words) => continuousDiagonal (discreteSpectrum F G hG)
    (canonicalRow hG (U i l)) (canonicalRow hG (v i)) (C R)
  refine ⟨fun R l => ∑ i, J i R l, fun w => ?_, ?_⟩
  · have hh (i : Fin n) : LineAsymptotic atTop id (fun R l =>
        J i R ((w,4,-2) :: l) - 8 * J i R ((w,2,-1) :: l) + 16 * J i R l) :=
      (he i (v i) (hfactors i).2.2 w).2
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum] using
      LineAsymptotic.finsetSum Finset.univ _ hh
  intro l T htc g b hg R
  have hint (d : C_c(H, ℂ)) : Integrable d dg :=
    d.continuous.integrable_of_hasCompactSupport d.hasCompactSupport
  have ho (i : Fin n) : ordinaryAction (U i l) = ordinaryWordOperator V l * ordinaryAction (u i) :=
    (hU i l).operator V (hint _) (hint _)
  have hT : T = ∑ i, ordinaryAction (U i l) * (ordinaryAction (v i)).adjoint := by
    simp only [T, hB, hprod, Finset.mul_sum, ho, mul_assoc]
  exact ordinaryCutoff_finite_period (fun i => U i l) v hT hg htc (hm R) (hc R)

/-- The ordinary cutoff expansion for smooth adelic tests, with no archimedean
compact-finiteness restriction. -/
theorem kpRankTwoOrdinarySmoothCutoff : KPRankTwoOrdinarySmoothCutoffStatement :=
  fun F _ _ => smoothCutoff F

end Langlands.KazhdanPatterson.RankTwoMoments
