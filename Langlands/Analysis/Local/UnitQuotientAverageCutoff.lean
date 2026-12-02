import Langlands.Analysis.Local.AffineUnitNormCutoff
import Langlands.Analysis.Local.CompactRightAverageCutoff
import Langlands.Analysis.Local.ModularCompactAverage

/-! # Compact right averaging on central quotient norm cutoffs -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set

universe v w

variable (A : Type v) [NormedRing A] [ProperSpace A] [IsUltrametricDist A]

local notation "Z" => Subgroup.center Aˣ
local notation "Q" => (Aˣ ⧸ Z)
local notation "cutoff" => (unitQuotientNormExhaustion Z)

/-- Compact right averaging can be inserted in each central quotient norm
truncation. A bounded support for the average stabilizes the truncations. -/
def UnitQuotientAverageCutoffStatement : Prop :=
  have := ‹IsUltrametricDist A›;
  ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure],
  ∀ (K : OpenSubgroup Aˣ), IsCompact (K : Set Aˣ) →
    (∀ u : Aˣ, u ∈ K → ‖(u : A) - 1‖ ≤ 1) →
  ∀ (H : Type w) [TopologicalSpace H] [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ],
  ∀ (t : H → Aˣ), Continuous t → (∀ k, t k ∈ K) →
  ∀ (f : Q → ℂ), Continuous f → ∀ d : ℕ,
    (∀ q ∉ cutoff d, (∫ k, f (q * (t k : Q)) ∂μ) = 0) →
    ∀ n : ℕ, (∫ q in cutoff n, f q ∂ν) = (∫ q in cutoff (min n d), f q ∂ν) ∧
      ‖∫ q in cutoff n, f q ∂ν‖ ≤ ∫ q in cutoff d, ‖f q‖ ∂ν

theorem unitQuotientAverageCutoff : UnitQuotientAverageCutoffStatement.{v, w} A := by
  intro _ _ ν _ K hK hSmall H _ _ _ _ _ _ μ _ t ht htK f hf d hSupport n
  have hVal := Units.isOpenEmbedding_val (R := A)
  have : T2Space Aˣ := hVal.isEmbedding.t2Space
  have : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Q :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology
      (QuotientGroup.isOpenQuotientMap_mk (N := Z))
  have hZ : IsClosed (Z : Set Aˣ) := by
    have hEq : (Z : Set Aˣ) = ⋂ a : Aˣ, {b | a * b = b * a} := by
      ext b
      simp [Subgroup.mem_center_iff]
    rw [hEq]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have : T1Space Q := QuotientGroup.t1Space_iff.mpr hZ
  let j := QuotientGroup.mk' Z
  let Kq := K.toSubgroup.map j
  have hKq : (Kq : Set Q) = QuotientGroup.mk '' (K : Set Aˣ) := rfl
  have hKqo : IsOpen (Kq : Set Q) :=
    hKq ▸ QuotientGroup.isOpenMap_coe (N := Z) _ K.isOpen
  have hKqc : IsCompact (Kq : Set Q) :=
    hKq ▸ hK.image QuotientGroup.continuous_mk
  let t' (k : H) : Q := t k
  have ht' : Continuous t' := QuotientGroup.continuous_mk.comp ht
  have hPres (k : H) : MeasurePreserving (fun q : Q => q * t' k) ν ν := by
    have hmem : t' k ∈ Kq := ⟨t k, htK k, rfl⟩
    have h := Langlands.ModularCompactAverage.modularCharacter_eq_one_of_mem Kq hKqo hKqc hmem
    refine ⟨(continuous_id.mul_const (t' k)).measurable, ?_⟩
    rw [Langlands.ModularCompactAverage.map_mul_right_eq_modularCharacter_smul, h, one_smul]
  have hRight (l : ℕ) (k : H) : (fun q => q * t' k) ⁻¹' cutoff l = cutoff l := by
    ext q
    exact unitQuotientNormCutoff_mul_right_iff Z l q (t k) (hSmall _ (htK k))
      (hSmall _ (K.inv_mem (htK k)))
  obtain ⟨hEq, hBound⟩ := compactRightAverageCutoff ν μ t' ht' hPres f hf
    (cutoff n) (cutoff d) ((cutoff).isCompact _) ((cutoff).isCompact _) (hRight n) (hRight d) hSupport
  have hInter : cutoff n ∩ cutoff d = cutoff (min n d) := by
    rcases le_total n d with h | h
    · rw [min_eq_left h, inter_eq_left.mpr ((cutoff).subset h)]
    · rw [min_eq_right h, inter_eq_right.mpr ((cutoff).subset h)]
  exact ⟨hInter ▸ hEq, hBound⟩

end Langlands.QuotientIntegration
