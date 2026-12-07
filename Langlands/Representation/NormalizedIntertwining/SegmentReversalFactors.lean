import Langlands.Representation.NormalizedIntertwining.SegmentReversalStages
import Langlands.Representation.NormalizedIntertwining.NormalizedComposition

/-! The normalizing factors for a simultaneous reversal. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T" => F.canonicalTopologicalData
local notation "B₀" => segmentShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T k π
local notation "D₀" => segmentLocalBlocks T n k π

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
private theorem segmentReversal_pairFactors_eq
    {L : Fin (B₀).length → Fin (B₀).length → ℂ[X]}
    {e : Fin (B₀).length → Fin (B₀).length → ℂˣ × ℤ}
    {L' : ∀ i : Fin m, Fin (k i + 1) → Fin (k i + 1) → ℂ[X]}
    {e' : ∀ i : Fin m, Fin (k i + 1) → Fin (k i + 1) → ℂˣ × ℤ}
    (h : IsInversionPairFactors.{uF, uV} F ψ ν (B := B₀) w ρ₀ L e)
    (h' : ∀ i : Fin m, IsInversionPairFactors.{uF, uV} F ψ ν (B := S₀ i)
      Fin.revPerm (D₀ i) (L' i) (e' i))
    (i : Fin m) (ab : Fin (k i + 1) × Fin (k i + 1))
    (hab : ab ∈ permutationInversions (k i + 1) Fin.revPerm) :
    let x := segmentPosition k ⟨i, ab.1⟩
    let y := segmentPosition k ⟨i, ab.2⟩
    L x y = L' i ab.1 ab.2 ∧ e x y = e' i ab.1 ab.2 := by
  let := (T).topology
  let x := segmentPosition k ⟨i, ab.1⟩
  let y := segmentPosition k ⟨i, ab.2⟩
  have hxy : (x, y) ∈ permutationInversions (B₀).length w :=
    (mem_segmentReversal_inversions_positions k i i ab.1 ab.2).mpr
      ⟨rfl, ((mem_permutationInversions_iff _ _ _).mp hab).1⟩
  let P (q q' : Σ j, Fin (k j + 1)) (l : ℂ[X]) (ε : ℂˣ × ℤ) : Prop :=
    let := (T).generalLinearTopologicalGroup (n q'.1 + 1)
    IsBlockPairLPolynomial.{uF, uV} F ψ ν (π q.1) (π q'.1).contragredient l ∧
      IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (π q.1) (π q'.1).contragredient ε
  have h₁ : P ((segmentPosition k).symm x) ((segmentPosition k).symm y) (L x y) (e x y) :=
    h (x, y) hxy
  have hx : (segmentPosition k).symm x = ⟨i, ab.1⟩ := (segmentPosition k).symm_apply_apply _
  have hy : (segmentPosition k).symm y = ⟨i, ab.2⟩ := (segmentPosition k).symm_apply_apply _
  have hg : P ⟨i, ab.1⟩ ⟨i, ab.2⟩ (L x y) (e x y) := by
    rwa [hx, hy] at h₁
  have hl : P ⟨i, ab.1⟩ ⟨i, ab.2⟩ (L' i ab.1 ab.2) (e' i ab.1 ab.2) :=
    h' i ab hab
  let := (T).generalLinearTopologicalGroup (n i + 1)
  let δ := (π i).contragredient
  exact ⟨RankinSelberg.IsLanglandsPairLPolynomial.unique.{uF, uV, uV}
      (F := F) (ψ := ψ) (ν := ν.val) (π := π i) (σ := δ) hg.1 hl.1,
    RankinSelberg.IsLanglandsPairEpsilonFactor.unique.{uF, uV, uV}
      (F := F) (ψ := ψ) (ν := ν.val) (π := π i) (σ := δ) hg.2 hl.2⟩

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 800000 in
/-- The numerator and denominator of the normalizing factor split over the segments. -/
theorem normalizingFactors_segmentReversal
    {L : Fin (B₀).length → Fin (B₀).length → ℂ[X]}
    {e : Fin (B₀).length → Fin (B₀).length → ℂˣ × ℤ}
    {L' : ∀ i : Fin m, Fin (k i + 1) → Fin (k i + 1) → ℂ[X]}
    {e' : ∀ i : Fin m, Fin (k i + 1) → Fin (k i + 1) → ℂˣ × ℤ}
    (h : IsInversionPairFactors.{uF, uV} F ψ ν (B := B₀) w ρ₀ L e)
    (h' : ∀ i : Fin m, IsInversionPairFactors.{uF, uV} F ψ ν (B := S₀ i)
      Fin.revPerm (D₀ i) (L' i) (e' i))
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    let s := segmentParametersWithOffsets k a t
    (normalizingNumerator T w L s = ∏ i, normalizingNumerator T Fin.revPerm (L' i) (a i)) ∧
      (normalizingDenominator T w L e s = ∏ i, normalizingDenominator T Fin.revPerm (L' i) (e' i) (a i)) := by
  let s := segmentParametersWithOffsets k a t
  have hs (i : Fin m) (j : Fin (k i + 1)) : s (segmentPosition k ⟨i, j⟩) = a i j + t i := by
    exact congrArg (fun q : Σ l, Fin (k l + 1) => a q.1 q.2 + t q.1)
      ((segmentPosition k).symm_apply_apply ⟨i, j⟩)
  constructor
  · change normalizingNumerator T w L s = _
    unfold normalizingNumerator
    rw [prod_segmentReversal_inversions]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun ab hab => ?_
    rw [(segmentReversal_pairFactors_eq ψ ν n k π h h' i ab hab).1, hs i ab.1, hs i ab.2]
    rw [show 1 + (a i ab.1 + t i) - (a i ab.2 + t i) = 1 + a i ab.1 - a i ab.2 by ring]
  · change normalizingDenominator T w L e s = _
    unfold normalizingDenominator
    rw [prod_segmentReversal_inversions]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun ab hab => ?_
    obtain ⟨hL, he⟩ := segmentReversal_pairFactors_eq ψ ν n k π h h' i ab hab
    rw [hL, he, hs i ab.1, hs i ab.2, add_sub_add_right_eq_sub]

end Langlands.NormalizedIntertwining
