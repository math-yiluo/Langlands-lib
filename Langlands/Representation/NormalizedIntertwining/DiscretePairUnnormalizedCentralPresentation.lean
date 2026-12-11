import Langlands.Representation.NormalizedIntertwining.DiscretePairCompactDenominatorEvaluation
import Langlands.Representation.NormalizedIntertwining.UnnormalizedSpecifiedDenominator

/-! # The unnormalized two-block presentation with the central denominator -/

noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Classification RankinSelberg PadicField.TopologicalData
open Plancherel Plancherel.StandardIntertwining Plancherel.UnramifiedOperatorFamily
open _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance centralPresentationFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance centralPresentationFieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance centralPresentationFieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance centralPresentationFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing T
local instance centralPresentationFieldT2 : T2Space F.Carrier := (T).fieldT2
local instance centralPresentationGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance centralPresentationGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

variable {F} {T' : F.TopologicalData}

/-- Every central-denominator root belongs to one cut line and has a cofactor
nonzero there. -/
theorem segmentPairCentralDenominator_factor_of_root (Δ Δ' : Segment.{uV, uF} T')
    (hω : ‖centeredSegmentUniformizerScalar Δ‖ = 1)
    (hω' : ‖centeredSegmentUniformizerScalar Δ'‖ = 1) (z : ℂ)
    (hz : (segmentPairCentralDenominator Δ Δ').eval (spectralPoint T'.residueCardinality z) = 0) :
    let x := spectralPoint T'.residueCardinality z
    ∃ (j : Fin (min Δ.length Δ'.length)) (D : ℂ[X]),
      z.re = (j.val : ℝ) - (((Δ.length : ℝ) + (Δ'.length : ℝ) - 2) / 2) ∧
      D.eval x ≠ 0 ∧ segmentPairCentralDenominator Δ Δ' = (1 - C x⁻¹ * X) * D := by
  apply discretePairCentralDenominator_simple _ _ _ T'.residueCardinality_gt_one Δ.rank_pos
    _ _ ?_ z hz
  intro j
  simp [norm_pow, hω, hω']

private theorem segmentPairCentralDenominator_eval_ne_zero_of_re_pos
    (Δ Δ' : Segment.{uV, uF} T') (hω : ‖centeredSegmentUniformizerScalar Δ‖ = 1)
    (hω' : ‖centeredSegmentUniformizerScalar Δ'‖ = 1) {z : ℂ} (hz : 0 < z.re) :
    (segmentPairCentralDenominator Δ Δ').eval (spectralPoint T'.residueCardinality z) ≠ 0 := by
  intro h
  obtain ⟨j, D, hj, _, _⟩ := segmentPairCentralDenominator_factor_of_root Δ Δ' hω hω' z h
  have h₀ : (j.val : ℝ) + 1 ≤ Δ.length := by
    exact_mod_cast Nat.succ_le_of_lt (j.isLt.trans_le (min_le_left _ _))
  have h₁ : (j.val : ℝ) + 1 ≤ Δ'.length := by
    exact_mod_cast Nat.succ_le_of_lt (j.isLt.trans_le (min_le_right _ _))
  linarith

variable (F) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]

local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin _))

set_option Elab.async false in
/-- Two equal-cuspidal-rank segment quotients with unit-modulus centered
uniformizer scalars have an unnormalized presentation with the cut denominator. -/
def DiscretePairUnnormalizedCentralPresentationStatement : Prop :=
  have := ‹μF.IsAddHaarMeasure›;
  have := ‹BorelSpace F.Carrier›;
  ∀ {N : ℕ} (B : BlockShape N) (π : Blocks.{uF, max uF uV} T B)
    (hB : B.length = 2) (Δ : Fin B.length → Segment.{max uF uV, uF} T)
    (hΔ : ∀ i, (Δ i).degree = B.size i),
    (∀ i, (T).IsSegmentQuotient (Δ i) ((hΔ i).symm ▸ π i)) →
    (∀ i, (π i).IsIrreducible ∧ (π i).IsAdmissible) →
    (∀ i, ‖centeredSegmentUniformizerScalar (Δ i)‖ = 1) →
    let i₀ := Fin.cast hB.symm (0 : Fin 2)
    let i₁ := Fin.cast hB.symm (1 : Fin 2)
    (Δ i₁).rank = (Δ i₀).rank →
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation μF σ π P ∧ ∀ s,
        P.denAt s = segmentOpenUniformizerScalar (Δ i₁) (s i₁) ^ min (Δ i₀).length (Δ i₁).length *
          (segmentPairCentralDenominator (Δ i₀) (Δ i₁)).eval
            (spectralPoint (T).residueCardinality (s i₀ - s i₁))

private theorem mem_reversal_inversions_two {N : ℕ} (B : BlockShape N)
    (hB : B.length = 2) {ij : Fin B.length × Fin B.length}
    (h : ij ∈ permutationInversions B.length Fin.revPerm) :
    ij = (Fin.cast hB.symm (0 : Fin 2), Fin.cast hB.symm (1 : Fin 2)) := by
  have hlt : ij.1.val < ij.2.val :=
    ((Finset.mem_filter.mp h).2.1 : ij.1 < ij.2)
  have hlt' := ij.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_cast] <;> omega

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 1500 in
theorem exists_discretePairUnnormalizedCentralPresentation :
    DiscretePairUnnormalizedCentralPresentationStatement.{uF, uV} F μF := by
  intro N B π hB Δ hΔ hquot hπ hω i₀ i₁ hrank
  cases N with
  | zero => have := B.length_le; omega
  | succ m =>
    let V := targetRadical F B (Fin.revPerm : Equiv.Perm (Fin B.length))
    let I := (B.unipotentSubgroup F.Carrier).subgroupOf V
    let Q := QuotientSpace (U := B.unipotentSubgroup F.Carrier) V
    let _ : MeasurableSpace V := borel V
    let _ : BorelSpace V := ⟨rfl⟩
    let _ : MeasurableSpace I := borel I
    let _ : BorelSpace I := ⟨rfl⟩
    let _ : MeasurableSpace Q := borel Q
    let _ : BorelSpace Q := ⟨rfl⟩
    obtain ⟨μV, μI, hVhaar, hVreg, hVinv, hIhaar, hIreg, hIinv, hqν⟩ :=
      exists_isCompatible_inversionMeasure F B (Fin.revPerm : Equiv.Perm (Fin B.length)) μF
    have : IsHaarMeasure μV := hVhaar
    have : μV.Regular := hVreg
    have : IsMulRightInvariant μV := hVinv
    have : IsHaarMeasure μI := hIhaar
    have : μI.Regular := hIreg
    have : IsMulRightInvariant μI := hIinv
    let A := embeddedInducing T B π 0
    have hadm : A.IsAdmissible := embeddedInducing_zero_isAdmissible hπ
    have hfin : A.HasFiniteLength := embeddedInducing_zero_hasFiniteLength hπ
    obtain ⟨D, hcoeff⟩ := exists_coefficientGrowth F B A hadm hfin
    let E := (m + 1) * D
    let b := discretePairCompactDenominator F B hB Δ
    let Ω := decayRegion F B Fin.revPerm E ∩ {χ | b.val χ ≠ 0}
    have hΩ : IsOpen Ω :=
      (isOpen_decayRegion F B Fin.revPerm E).inter
        (isOpen_ne_fun (continuous_unramifiedRegularFunction _ b) continuous_const)
    have hb (s : Fin B.length → ℂ) :
        b.val (parameterMap F B (parameterPoint T s)) =
          segmentOpenUniformizerScalar (Δ i₁) (s i₁) ^ min (Δ i₀).length (Δ i₁).length *
            (segmentPairCentralDenominator (Δ i₀) (Δ i₁)).eval
              (spectralPoint (T).residueCardinality (s i₀ - s i₁)) :=
      discretePairCompactDenominatorEvaluation F B hB Δ s
    have hb_ne (s : Fin B.length → ℂ) (hs : 0 < (s i₀ - s i₁).re) :
        b.val (parameterMap F B (parameterPoint T s)) ≠ 0 := by
      rw [hb]
      exact mul_ne_zero (pow_ne_zero _ (segmentOpenUniformizerScalar_ne_zero _ _))
        (segmentPairCentralDenominator_eval_ne_zero_of_re_pos _ _ (hω i₀) (hω i₁) hs)
    obtain ⟨c, hc⟩ := exists_forall_mem_decayRegion F B Fin.revPerm E
    have hlarge (s : Fin B.length → ℂ) (hs : max c 0 < (s i₀ - s i₁).re) :
        parameterMap F B (parameterPoint T s) ∈ Ω := by
      refine ⟨hc s ?_, hb_ne s ((le_max_right c 0).trans_lt hs)⟩
      intro ij hij
      rw [mem_reversal_inversions_two B hB hij]
      exact (le_max_left c 0).trans_lt hs
    have hne : ∃ s, parameterMap F B (parameterPoint T s) ∈ Ω := by
      let s : Fin B.length → ℂ := fun i => if i = i₀ then ↑(max c 0 + 1) else 0
      have hne : i₁ ≠ i₀ := fun he => by
        have := congrArg Fin.val he
        change 1 = 0 at this
        omega
      exact ⟨s, hlarge s (by simp [s, hne])⟩
    have hfull (χ : Ω) := domain_twist_eq_top F B Fin.revPerm μF μV μI hqν
      A hadm D hcoeff χ.2.1
    have hpoly :=
      discretePairCompactNumerator.{uF, uV} F B μF μV μI hqν π hB Δ hΔ hquot hrank Ω hfull
    obtain ⟨P, hPden, hP⟩ := exists_presentation_with_compact_denominator.{uF, max uF uV}
      F B Fin.revPerm
      μF μV μI hqν π Ω hΩ hne b (fun χ => χ.2.2) (fun χ hχ => hfull ⟨χ, hχ⟩) hpoly
    refine ⟨P, ⟨max c 0, fun s hs => hP s (hlarge s (hs (i₀, i₁) ?_))⟩, fun s => ?_⟩
    · have hlt : i₀ < i₁ := by
        change (0 : ℕ) < 1
        decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Fin.rev_lt_rev.mpr hlt⟩
    · rw [RationalFamily.denAt, hPden]
      exact hb s

end Langlands.NormalizedIntertwining.Unnormalized
