import Langlands.Representation.NormalizedIntertwining.DiscretePairCompactDenominatorEval
import Langlands.Representation.NormalizedIntertwining.UnnormalizedPrescribedDenominator

/-! # The cut polynomial in a rational presentation of a two-block integral -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Unnormalized

open Aubert.General Classification GeneralLinear MeasureTheory MeasureTheory.Measure
open PadicField.TopologicalData Plancherel Plancherel.StandardIntertwining
open Plancherel.UnramifiedOperatorFamily RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance discretePresentationFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance discretePresentationFieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance discretePresentationFieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance discretePresentationFieldRing : IsTopologicalRing F.Carrier := isTopologicalRing (T)
local instance discretePresentationFieldT2 : T2Space F.Carrier := (T).fieldT2
local instance discretePresentationFieldSecondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology _
local instance discretePresentationGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance discretePresentationGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1))

local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin B.length))
local notation "V" => targetRadical F B σ
local notation "I" => Subgroup.subgroupOf (B.unipotentSubgroup F.Carrier) V
local notation "Q" => QuotientSpace (U := B.unipotentSubgroup F.Carrier) V

local instance discretePresentationTargetMeasurable : MeasurableSpace V := borel _
local instance discretePresentationTargetBorel : BorelSpace V := ⟨rfl⟩
local instance discretePresentationIntersectionMeasurable : MeasurableSpace I := borel _
local instance discretePresentationIntersectionBorel : BorelSpace I := ⟨rfl⟩
local instance discretePresentationQuotientMeasurable : MeasurableSpace Q := borel _
local instance discretePresentationQuotientBorel : BorelSpace Q := ⟨rfl⟩

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- For a pair of segment heads of equal cuspidal rank with unitary cut phases,
the unnormalized reversal admits a denominator that evaluates to the central
cut polynomial times an everywhere nonzero regular multiplier. -/
theorem exists_discretePairPresentation [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (hB : B.length = 2)
    (π : Blocks.{uF, max uF uV} T B)
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (Δ : Fin B.length → Segment.{max uF uV, uF} T) (hΔ : ∀ i, (Δ i).degree = B.size i)
    (hhead : ∀ i, (T).IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i)) :
    let i := Fin.cast hB.symm (0 : Fin 2)
    let j := Fin.cast hB.symm (1 : Fin 2)
    (Δ j).rank = (Δ i).rank →
    (∀ k, ‖segmentPairCutPhase (Δ i) (Δ j) k‖ = 1) →
    ∃ (U : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
      (d : RegularFunction T (Fin B.length)),
      IsUnnormalizedPresentation μF σ π U ∧
      (∀ s, regularEval T d s ≠ 0) ∧
      (∀ s, U.denAt s = regularEval T d s *
        (segmentPairCentralPolynomial (Δ i) (Δ j)).eval
          (spectralPoint (T).residueCardinality (s i - s j))) := by
  intro i j hrank hphase
  obtain ⟨μV, μI, hVhaar, hVreg, hVinv, hIhaar, hIreg, hIinv, hqν⟩ :=
    exists_isCompatible_inversionMeasure F B σ μF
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
  let b := discretePairCompactDenominator F B hB Δ
  let a := segmentOpenUniformizerRegular F B j (Δ j)
  let d := parameterRegular F B a ^ min (Δ i).length (Δ j).length
  have hd (s : Fin B.length → ℂ) :
      regularEval T d s =
        segmentOpenUniformizerScalar (Δ j) (s j) ^ min (Δ i).length (Δ j).length := by
    change (regularEvalHom T s) (parameterRegular F B a ^ _) = _
    rw [map_pow]
    exact congrArg (fun z : ℂ => z ^ min (Δ i).length (Δ j).length)
      (regularEval_segmentOpenUniformizerRegular F B j (Δ j) s)
  have hd₀ (s : Fin B.length → ℂ) : regularEval T d s ≠ 0 := by
    rw [hd]
    exact pow_ne_zero _ (segmentOpenUniformizerScalar_ne_zero (Δ j) (s j))
  have hden (s : Fin B.length → ℂ) :
      regularEval T (parameterRegular F B b) s = regularEval T d s *
        (segmentPairCentralPolynomial (Δ i) (Δ j)).eval
          (spectralPoint (T).residueCardinality (s i - s j)) := by
    rw [hd]
    exact discretePairCompactDenominator_eval F B hB Δ s
  have hij : (i, j) ∈ permutationInversions B.length σ := by
    rw [mem_permutationInversions_iff]
    constructor
    · exact show (0 : ℕ) < 1 by decide
    · change (σ j).val < (σ i).val
      simp [Fin.revPerm, Fin.val_rev, i, j, hB]
  have hb : ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
      regularEval T (parameterRegular F B b) s ≠ 0 := by
    let c := min (Δ i).length (Δ j).length
    refine ⟨(c : ℝ), fun s hs => ?_⟩
    rw [hden]
    refine mul_ne_zero (hd₀ s) ?_
    intro hzero
    obtain ⟨k, _, hk, _, _⟩ :=
      segmentPairCentralPolynomial_simple (Δ i) (Δ j) hphase (s i - s j) hzero
    have hgap : (c : ℝ) < (s i - s j).re := hs (i, j) hij
    have hk' : (k.val : ℝ) < (c : ℝ) := by exact_mod_cast k.isLt
    have hi' : (1 : ℝ) ≤ (Δ i).length := by exact_mod_cast (Δ i).length_pos
    have hj' : (1 : ℝ) ≤ (Δ j).length := by exact_mod_cast (Δ j).length_pos
    linarith only [hk, hgap, hk', hi', hj']
  obtain ⟨U, hU, hUden⟩ := exists_unnormalizedPresentation_of_compactNumerator
    F B σ π μF μV μI hqν hadm D hcoeff b
    (discretePairCompactNumerator.{uF, uV} F B μF μV μI hqν π hB Δ hΔ
      (fun i => (hhead i).isSegmentQuotient) hrank (decayRegion F B σ ((m + 1) * D))
      (fun χ => domain_twist_eq_top F B σ μF μV μI hqν A hadm D hcoeff χ.2)) hb
  refine ⟨U, d, hU, hd₀, fun s => ?_⟩
  change regularEval T U.den s = _
  rw [hUden, hden]

end Langlands.NormalizedIntertwining.Unnormalized
