import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCutoff
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction

noncomputable section
open MeasureTheory
open scoped CompactlySupported
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Automorphic.GroupSchemeFunctions
open private restricted_row_op cutoff_sandwich cutoff_eq
  from Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryRows
attribute [local irreducible] IsTraceClass operatorTrace

section Rows
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

private theorem sum_diagonals [TopologicalSpace X] {ι : Type} (s : Finset ι)
    (T : ι → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (d : ι → X → ℂ) (h : ∀ i, HasContinuousDiagonal (T i) (d i)) :
    HasContinuousDiagonal (∑ i ∈ s, T i) (fun x => ∑ i ∈ s, d i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => 0, continuous_const, fun v => ?_, fun x => ?_⟩
    · simp only [_root_.zero_apply, inner_zero_left]
      exact Lp.coeFn_zero ℂ 2 ν
    exact ⟨fun _ => 0, continuous_const, Lp.coeFn_zero ℂ 2 ν, (map_zero _).symm⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    (P : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace P] {D : Set X}

private theorem projected_rows {A B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {k m : X → Lp ℂ 2 ν} (ha : HasCutoffRows A k D)
    (hb : HasCutoffRows B m D) (hD : MeasurableSet D) (hA : Commute P.starProjection A)
    (hB : Commute P.starProjection B.adjoint) :
    let χ := quotientL2Indicator (ν := ν) hD
    let Q := χ * (P.starProjection * (A * B.adjoint) * P.starProjection) * χ
    IsTraceClass Q ∧ (∫ x in D, inner ℂ (k x) (m x) ∂ν) =
      operatorTrace Q + continuousDiagonal P k m D := by
  intro χ Q
  obtain ⟨ht,hi,he⟩ := (ha.submodule P).trace (hb.submodule P) hD
  have hj := ((ha.submodule Pᗮ).trace (hb.submodule Pᗮ) hD).2.1
  rw [← ContinuousLinearMap.comp_assoc (A ∘L P.subtypeL), restricted_row_op P hA hB] at ht he
  change operatorTrace Q = _ at he
  refine ⟨ht,?_⟩
  rw [he, continuousDiagonal]
  erw [← integral_add hi hj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Function.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rw [← inner_add_right, ← Submodule.starProjection_apply, ← Submodule.starProjection_apply,
      Submodule.starProjection_add_starProjection_orthogonal]

/-- For a finite sum, take traces of the projected products with cutoffs on
both sides, then use the trace-class hypothesis only on the full compression. -/
theorem cutoff_rows_finite_split {ι : Type} [Fintype ι] {A B : ι → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {k m : ι → X → Lp ℂ 2 ν}
    (ha : ∀ i, HasCutoffRows (A i) (k i) D) (hb : ∀ i, HasCutoffRows (B i) (m i) D)
    (hD : MeasurableSet D) (hA : ∀ i, Commute P.starProjection (A i))
    (hB : ∀ i, Commute P.starProjection (B i).adjoint) {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (hs : T = ∑ i, A i * (B i).adjoint)
    (ht : IsTraceClass (P.orthogonalProjectionOnto ∘L T ∘L P.subtypeL)) :
    (∫ x in D, ∑ i, inner ℂ (k i x) (m i x) ∂ν) =
      subspaceCutoffTrace P (P.orthogonalProjectionOnto ∘L T ∘L P.subtypeL) hD +
        ∑ i, continuousDiagonal P (k i) (m i) D := by
  let χ := quotientL2Indicator (ν := ν) hD
  let S := P.starProjection
  let Q := fun i => χ * (S * (A i * (B i).adjoint) * S) * χ
  have hp := fun i => projected_rows P (ha i) (hb i) hD (hA i) (hB i)
  have hq := (operatorTrace_finsetSum Finset.univ Q fun i _ => (hp i).1).2
  have he : ∑ i, Q i = χ * (S * T * S) * χ := by
    simp only [hs, Finset.sum_mul, Finset.mul_sum, Q]
  rw [he] at hq
  have ht' : IsTraceClass (S * T * S) := isTraceClass_sandwich
    (P.orthogonalProjectionOnto ∘L T ∘L P.subtypeL) P.subtypeL P.orthogonalProjectionOnto ht
  rw [integral_finsetSum _ fun i _ => ((ha i).trace (hb i) hD).2.1]
  simp_rw [fun i => (hp i).2]
  rw [Finset.sum_add_distrib, ← hq]
  exact congrArg (· + _) (cutoff_sandwich (S * T * S) ht' hD)

end Rows

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
  Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.Automorphic.DiscreteHeckeIsolation Langlands.TraceFormula
open scoped CategoryTheory.MonObj
variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (1+1))
local notation "Disc" => discreteSpectrum F G hGL
local notation "Y" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "L₂" => CanonicalL2 F 1

/-- A single test presentation computes the diagonal of a finite sum of
products of ordinary actions, including the empty sum. -/
theorem ordinaryCutoff_finite_period {n : ℕ} {T : L₂ →L[ℂ] L₂}
    (u v : Fin n → C_c(H, ℂ)) {g : C_c(H, ℂ)} {b : ℂ}
    (hprod : T = ∑ i, ordinaryAction (u i) * (ordinaryAction (v i)).adjoint)
    (hg : T = b • ordinaryAction g) (ht : IsTraceClass (ordinaryDiscrete (K := F) T))
    {C : Set Y} (hm : MeasurableSet C) (hc : IsCompact C) :
    ordinaryCutoffTrace (K := F) T hm +
      (∑ i, continuousDiagonal Disc (canonicalRow hGL (u i)) (canonicalRow hGL (v i)) C) =
        b * ∫ x in C, canonicalPeriod hGL g x ∂μ := by
  let := separable_canonicalL2 hGL
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hGL
  have := canonicalMeasure_isOpenPosMeasure F G centralSplitTorusCharacter hGL
  have hi (d : C_c(H, ℂ)) : Integrable d dg := d.continuous.integrable_of_hasCompactSupport d.hasCompactSupport
  have hp : HasContinuousDiagonal T
      (fun x => ∑ i, inner ℂ (canonicalRow hGL (u i) x) (canonicalRow hGL (v i) x)) := by
    rw [hprod]
    exact sum_diagonals Finset.univ _ _ fun i => canonicalProduct_diagonal hGL (u i) (v i) (hi _) (hi _)
  have hs : HasContinuousDiagonal T (fun x => b * canonicalPeriod hGL g x) := by
    rw [hg]
    exact (canonicalPeriod_diagonal hGL g (hi _)).smul b
  have he (i : Fin n) : Commute (Disc).starProjection (ordinaryAction (v i)).adjoint := by
    have h := congrArg star (commute_discrete_canonical hGL (v i) (hi _)).eq.symm
    rw [star_mul, star_mul, (isSelfAdjoint_starProjection Disc).star_eq] at h
    exact h
  rw [← integral_const_mul, ← hp.unique hs, cutoff_eq]
  exact (cutoff_rows_finite_split Disc (fun i => canonicalRow_cutoff hGL (u i) (hi _) hc)
    (fun i => canonicalRow_cutoff hGL (v i) (hi _) hc) hm
    (fun i => commute_discrete_canonical hGL (u i) (hi _)) he hprod ((tcDisc (K := F) _).mp ht)).symm

end Langlands.KazhdanPatterson.RankTwoMoments
