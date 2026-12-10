import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingShuffle
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImageBase

/-! # The range induction for segments with decreasing upper endpoints -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private normalizedValue_comp_apply_of_perm_eq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandSegmentExchange
open private exists_normalizedValue_relabel from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem normalizedRanges_eq_of_same_source
    (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B} {s : Fin B.length → ℂ}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {w : Equiv.Perm (Fin B.length)}
    {A D : InducedMap π s (permutedBlocks w π) (permutedParameter w s)}
    (hA : IsNormalizedValue S a w π s A) (hD : IsNormalizedValue S a w π s D) :
    inducedFunctionRange A = inducedFunctionRange D := by
  obtain ⟨E, hE⟩ := exists_normalizedValue_of_nonnegativeInversions hH a π hπ 1 s
    (by simp [permutationInversions_id_eq_empty])
  have he (f : inducedKFinite π s) : (A.val f).val = (D.val f).val := by
    have hf := normalizedValue_comp_apply_of_perm_eq (B := B) (π := π) (t := s) (mul_one w)
      (hC a N B π hπ 1 w) hE hD hA f
    rw [normalizedValue_one S a hE] at hf
    exact hf
  ext g
  change (∃ f, (A.val f).val = g) ↔ (∃ f, (D.val f).val = g)
  simp only [he]

private theorem reversalInversions_nonnegative {m : ℕ} (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (p : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)))
    (hp : p ∈ permutationInversions (∑ i, (k i + 1)) (segmentReversal k)) :
    0 ≤ (segmentParameter k μ p.1 - segmentParameter k μ p.2).re := by
  obtain ⟨i, j⟩ := p
  obtain ⟨⟨a, a'⟩, rfl⟩ := (segmentPosition k).surjective i
  obtain ⟨⟨b, b'⟩, rfl⟩ := (segmentPosition k).surjective j
  obtain ⟨rfl, hab⟩ := (mem_segmentReversal_inversions_positions k a b a' b').mp hp
  rw [segmentParameter_position, segmentParameter_position]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  have hle : (a'.val : ℝ) ≤ b'.val := by exact_mod_cast hab.le
  linarith

private theorem normalizedValue_of_sourceProduct_eq
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B} {t : Fin B.length → ℂ}
    {x y p v w : Equiv.Perm (Fin B.length)} (hp : y * x = p) (hw : v = w) :
    let Bx := permutedShape B x
    let By := permutedShape Bx y
    let δ := permutedBlocks (B := Bx) y (permutedBlocks x π)
    let ty := permutedParameter (B := Bx) y (permutedParameter (B := B) x t)
    ∀ K, IsNormalizedValue S a (B := By) v δ ty K →
      ∃ A, IsNormalizedValue S a (B := permutedShape B p) w (permutedBlocks p π)
        (permutedParameter (B := B) p t) A ∧ inducedFunctionRange A = inducedFunctionRange K := by
  intro Bx By δ ty K hK
  subst p w
  exact ⟨K, hK, rfl⟩

set_option maxHeartbeats 2300000 in
private theorem leadingInnerValue_exists
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (a : Fˣ) {m : ℕ} (n k : Fin (m + 2) → ℕ) (π : ∀ i, Block F (n i + 1))
    (μ : Fin (m + 2) → ℂ)
    (hπ : (π 0).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π 0) x) :
    let C := leadingCoarseShape n k
    let R := leadingRefinement n k 1
    let σ := leadingInnerReversal n k 1
    let δ := leadingInnerBlocks n k 1 π
    let v := leadingInnerParameter n k 1 μ
    ∃ (E : InternalRefinementMap (B := C) (R := R) σ δ v (0 : Fin 2)),
      IsNormalizedValue S a (B := R (0 : Fin 2)) (σ (0 : Fin 2)) (δ (0 : Fin 2)) (v (0 : Fin 2)) E := by
  intro C R σ δ v
  apply exists_normalizedValue_of_nonnegativeInversions hH a (δ (0 : Fin 2)) (fun _ => hπ)
  intro p hp
  have hij := ((mem_permutationInversions_iff _ _ _).mp hp).1.le
  have hle : (p.1.val : ℝ) ≤ p.2.val := by exact_mod_cast hij
  change 0 ≤ ((((k 0 : ℝ) / 2 - (p.1.val : ℝ) : ℝ) : ℂ) + μ 0 -
    ((((k 0 : ℝ) / 2 - (p.2.val : ℝ) : ℝ) : ℂ) + μ 0)).re
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  linarith

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 1500 in
private theorem leadingShuffle_of_tailRange
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hShuffle : DiscreteSeriesLeadingShuffleFor F S) (a : Fˣ) (m : ℕ)
    (n k : Fin (m + 2) → ℕ) (π : ∀ i, Block F (n i + 1)) (μ : Fin (m + 2) → ℂ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (q : Equiv.Perm (Fin (∑ i : Fin (m + 1), (k i.succ + 1)))) :
    let B := segmentShape n k
    let p := leadingTailOrder k q
    let t := segmentParameter k μ
    let δ := segmentBlocks (n := n) k π
    let Bk := segmentShape (fun i : Fin (m + 1) => n i.succ) (fun i => k i.succ)
    let tk := segmentParameter (fun i : Fin (m + 1) => k i.succ) (fun i => μ i.succ)
    let δk := segmentBlocks (n := fun i : Fin (m + 1) => n i.succ) (fun i => k i.succ) (fun i => π i.succ)
    let wk := segmentReversal (fun i : Fin (m + 1) => k i.succ)
    ∀ A D Aₖ Dₖ,
      IsNormalizedValue S a (B := permutedShape B p⁻¹) (segmentReversal k * p)
        (permutedBlocks (B := B) p⁻¹ δ) (permutedParameter (B := B) p⁻¹ t) A →
      IsNormalizedValue S a (B := B) (segmentReversal k) δ t D →
      IsNormalizedValue S a (B := permutedShape Bk q⁻¹) (wk * q)
        (permutedBlocks (B := Bk) q⁻¹ δk) (permutedParameter (B := Bk) q⁻¹ tk) Aₖ →
      IsNormalizedValue S a (B := Bk) wk δk tk Dₖ →
      inducedFunctionRange Aₖ = inducedFunctionRange Dₖ →
      inducedFunctionRange A = inducedFunctionRange D := by
  intro B p t δ Bk tk δk wk A D Aₖ Dₖ hA hD hAₖ hDₖ hTailRange
  obtain ⟨E, hE⟩ := leadingInnerValue_exists hH a n k π μ (hπ 0)
  let C := leadingCoarseShape n k
  let M (p : Equiv.Perm (Fin (∑ i : Fin (m + 1), (k i.succ + 1)))) (i : Fin 2) :=
    InternalRefinementMap (B := C) (R := leadingRefinement n k p)
      (leadingInnerReversal n k p) (leadingInnerBlocks n k p π) (leadingInnerParameter n k p μ) i
  let E₀ : M q (0 : Fin 2) := by
    dsimp only [M, InternalRefinementMap, leadingRefinement, leadingInnerReversal,
      leadingInnerBlocks, leadingInnerParameter, Fin.cases_zero]
    exact E
  let Q : ∀ i, M q i := Fin.cases (n := 1) (motive := M q) E₀ (fun _ => Aₖ)
  let P : ∀ i, M 1 i := Fin.cases (n := 1) (motive := M 1) E (fun _ => Dₖ)
  have hQ (i : Fin 2) := show IsNormalizedValue S a
      (B := leadingRefinement n k q i) (leadingInnerReversal n k q i)
      (leadingInnerBlocks n k q π i) (leadingInnerParameter n k q μ i) (Q i) from by
    fin_cases i
    · exact hE
    · exact hAₖ
  have hP (i : Fin 2) := show IsNormalizedValue S a
      (B := leadingRefinement n k 1 i) (leadingInnerReversal n k 1 i)
      (leadingInnerBlocks n k 1 π i) (leadingInnerParameter n k 1 μ i) (P i) from by
    fin_cases i
    · exact hE
    · exact hDₖ
  have hHead : inducedFunctionRange (Q (0 : Fin 2)) = inducedFunctionRange (P (0 : Fin 2)) := by
    dsimp only [Q, P, E₀, Fin.cases_zero]
    rfl
  have hTail : inducedFunctionRange (Q (1 : Fin 2)) = inducedFunctionRange (P (1 : Fin 2)) := hTailRange
  have hComparison := hShuffle a m n k q π μ hπ
  exact hComparison A D Q P hA hD hQ hP hHead hTail

/-- In decreasing upper-endpoint order, the two ranges agree for a decreasing
fine source, assuming the endpoint criterion for pair irreducibility. -/
def DiscreteSeriesDominanceOrderedRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (m : ℕ) (a : Fˣ) (n k : Fin (m + 1) → ℕ) (π : ∀ i, Block F (n i + 1))
    (μ : Fin (m + 1) → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    Antitone (fun i => (μ i).re + (k i : ℝ) / 2) →
    Antitone (fun j => (segmentParameter k μ (u j)).re) →
    let B := segmentShape n k
    let δ := segmentBlocks (n := n) k π
    let t := segmentParameter k μ
    let w := segmentReversal k
    ∀ H D, IsNormalizedValue S a (B := permutedShape B u⁻¹) (w * u)
        (permutedBlocks (B := B) u⁻¹ δ) (permutedParameter (B := B) u⁻¹ t) H →
      IsNormalizedValue S a (B := B) w δ t D →
      inducedFunctionRange H = inducedFunctionRange D

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 1500 in
private theorem dominanceOrderedRange
    (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hLead : DiscreteSeriesLeadingRangeFor F S) (hShuffle : DiscreteSeriesLeadingShuffleFor F S) :
    DiscreteSeriesDominanceOrderedRangeFor F S := by
  intro hI m
  induction m with
  | zero =>
    intro a n k π μ u hπ hUpper hFine
    have hu := eq_one_of_antitone_segmentParameter_of_le_one k μ u (Nat.le_refl 1) hFine
    subst u
    intro B δ t w H D hHVal hDVal
    have hB : B = permutedShape B 1⁻¹ := rfl
    have hδ : HEq δ (permutedBlocks (B := B) 1⁻¹ δ) := HEq.rfl
    have ht : HEq t (permutedParameter (B := B) 1⁻¹ t) := HEq.rfl
    have hw : HEq w (w * 1) := heq_of_eq (mul_one w).symm
    obtain ⟨H', hH', hHr⟩ := exists_normalizedValue_relabel
      (S := S) (a := a) (A := H) hB hδ ht hw hHVal
    exact hHr.symm.trans (normalizedRanges_eq_of_same_source hC hH (B := B) (π := δ)
      (s := t) (w := w) (A := H') (D := D) (fun i => hπ ((segmentPosition k).symm i).1) hH' hDVal)
  | succ m ih =>
    intro a n k π μ u hπ hUpper hFine B δ t w H D hHVal hDVal
    have hmax i : (μ i).re + (k i : ℝ) / 2 ≤ (μ 0).re + (k 0 : ℝ) / 2 :=
      hUpper (Fin.zero_le i)
    have hLeading := hLead hI a (m + 1) n k π hπ μ u hmax hFine
    dsimp only at hLeading
    obtain ⟨hl, K, hK, hHK⟩ := hLeading H hHVal
    let e := segmentSuffixStage k μ u 0 0
    let R := reverseInterval (r := ∑ i, (k i + 1)) 0 (k 0 + 1) hl
    let v := segmentLeadingRemainder k μ u
    let pre := R * e
    obtain ⟨q, hSource, hTailFine, hPermutation⟩ :=
      discreteSeries_leadingSegmentSplit (m + 1) k μ u hmax hFine hl
    let p := leadingTailOrder k q
    have hSrc : pre * u⁻¹ = p⁻¹ := by
      change u * pre⁻¹ = p at hSource
      rw [← hSource, mul_inv_rev, inv_inv]
    have hPerm : v * R = w * p := by
      change v * R = segmentReversal k * leadingTailOrder k q
      rw [segmentReversal_leadingSplit, leadingTailOrder, ← Equiv.permCongr_mul,
        Equiv.Perm.sumCongr_mul, mul_one]
      exact hPermutation
    obtain ⟨A, hA, hAr⟩ := normalizedValue_of_sourceProduct_eq
      (S := S) (a := a) (B := B) (π := δ) (t := t)
      (x := u⁻¹) (y := pre) (p := p⁻¹) (v := v * R) (w := w * p) hSrc hPerm K hK
    let nk : Fin (m + 1) → ℕ := fun i => n i.succ
    let kk : Fin (m + 1) → ℕ := fun i => k i.succ
    let mk : Fin (m + 1) → ℂ := fun i => μ i.succ
    let πk : ∀ i, Block F (nk i + 1) := fun i => π i.succ
    let Bk := segmentShape nk kk
    let δk := segmentBlocks (n := nk) kk πk
    let tk := segmentParameter kk mk
    let wk : Equiv.Perm (Fin (∑ i : Fin (m + 1), (k i.succ + 1))) := segmentReversal kk
    have hπk (i : Fin (m + 1)) := hπ i.succ
    have hδk (j : Fin Bk.length) := hπk ((segmentPosition kk).symm j).1
    have hUpperk : Antitone (fun i => (mk i).re + (kk i : ℝ) / 2) :=
      fun _ _ hij => hUpper (Fin.succ_le_succ_iff.mpr hij)
    obtain ⟨Aₖ, hAₖ⟩ := exists_normalizedValue_of_nonnegativeInversions hH (B := permutedShape Bk q⁻¹)
      a (permutedBlocks (B := Bk) q⁻¹ δk) (fun j => hδk (q j)) (wk * q)
      (permutedParameter (B := Bk) q⁻¹ tk) (by
        intro ij hij
        rw [Complex.sub_re]
        exact sub_nonneg.mpr (hTailFine ((mem_permutationInversions_iff _ _ _).mp hij).1.le))
    obtain ⟨Dₖ, hDₖ⟩ := exists_normalizedValue_of_nonnegativeInversions hH (B := Bk)
      a δk hδk wk tk (reversalInversions_nonnegative kk mk)
    have hTailRange := ih a nk kk πk mk q hπk hUpperk hTailFine Aₖ Dₖ hAₖ hDₖ
    have hComparison := leadingShuffle_of_tailRange hH hShuffle a m n k π μ hπ q
    have hLift := hComparison A D Aₖ Dₖ hA hDVal hAₖ hDₖ hTailRange
    exact hHK.trans (hAr.symm.trans hLift)

/-- The decreasing upper-endpoint range induction over both archimedean fields. -/
def DiscreteSeriesDominanceOrderedRangeStatement : Prop :=
  DiscreteSeriesDominanceOrderedRangeFor ℝ realParameterSystem ∧
    DiscreteSeriesDominanceOrderedRangeFor ℂ complexParameterSystem

theorem discreteSeriesDominanceOrderedRange : DiscreteSeriesDominanceOrderedRangeStatement :=
  ⟨dominanceOrderedRange realDiscreteSeriesNormalizedCocycle realDiscreteInversionHolomorphy
      discreteSeriesLeadingRange.1 discreteSeriesLeadingShuffle.1,
    dominanceOrderedRange ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesInversionHalfPlane.1 discreteSeriesLeadingRange.2 discreteSeriesLeadingShuffle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
