import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingRefinement
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSpectatorShuffle
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImage

/-! # Lifting the tail range comparison past the leading segment -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private exists_normalizedValue_relabel from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange
open private leadingTailOrder_inl leadingTailOrder_inr from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingRefinement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F]

set_option maxHeartbeats 2400000 in
private theorem internalTarget_eq {N : ℕ} (C : BlockShape N) (R : BlockRefinement C)
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)) (δ : ∀ i, Blocks F (R i))
    (v : ∀ i, Fin (R i).length → ℂ) (s : Fin C.length → ℂ) :
    let w := internalRefinementPermutation C R σ
    let T := fun i => permutedShape (R i) (σ i)
    inducedKFinite (flattenedBlocks (B := C) (S := T) (fun i => permutedBlocks (σ i) (δ i)))
        (complexRefinedParameter C T (fun i => permutedParameter (σ i) (v i)) s) =
      inducedKFinite (permutedBlocks (B := C.flatten R) w (flattenedBlocks (B := C) (S := R) δ))
        (permutedParameter w (complexRefinedParameter C R v s)) := by
  intro w T
  let e := C.flattenBlockEquiv R
  let e' := C.flattenBlockEquiv T
  let L := Σ i : Fin C.length, Fin (R i).length
  have hindex (p : L) : w⁻¹ (e p) = e ⟨p.1, (σ p.1)⁻¹ p.2⟩ := by
    obtain ⟨i, j⟩ := p
    rw [internalRefinementPermutation_inv, internalRefinementPermutation_apply]
  have hsize (p : L) : (C.flatten T).size (e' p) = (C.flatten R).size (w⁻¹ (e p)) := by
    rw [hindex, C.flatten_size_flattenBlockEquiv, C.flatten_size_flattenBlockEquiv]
    rfl
  have hblock (p : L) :
      HEq ((fun x : L => δ x.1 ((σ x.1)⁻¹ x.2)) (e'.symm (e' p)))
        ((fun x : L => δ x.1 x.2) (e.symm (w⁻¹ (e p)))) := by
    rw [hindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hparam (p : L) :
      (fun x : L => s x.1 + v x.1 ((σ x.1)⁻¹ x.2)) (e'.symm (e' p)) =
        (fun x : L => s x.1 + v x.1 x.2) (e.symm (w⁻¹ (e p))) := by
    rw [hindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hdata := inducingData_heq_of_labels
    (B := C.flatten T) (B' := permutedShape (C.flatten R) w)
    (π := flattenedBlocks (B := C) (S := T) (fun i => permutedBlocks (σ i) (δ i)))
    (π' := permutedBlocks (B := C.flatten R) w (flattenedBlocks (B := C) (S := R) δ))
    (s := complexRefinedParameter C T (fun i => permutedParameter (σ i) (v i)) s)
    (s' := permutedParameter w (complexRefinedParameter C R v s))
    e' e (fun _ => rfl) hsize hblock hparam
  exact Stages.inducedKFinite_congr (eq_of_heq hdata.2.1) hdata.2.2.1 hdata.2.2.2

private theorem permutedCarrier_congr {N : ℕ} {B B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ}
    {w : Equiv.Perm (Fin B.length)} {w' : Equiv.Perm (Fin B'.length)}
    (hB : B' = B) (hπ : HEq π' π) (ht : HEq t' t) (hw : HEq w' w) :
    inducedKFinite (permutedBlocks (B := B') w' π') (permutedParameter w' t') =
      inducedKFinite (permutedBlocks (B := B) w π) (permutedParameter w t) := by
  subst B'
  cases hπ
  cases ht
  cases hw
  rfl

variable {m : ℕ} (n k : Fin (m + 2) → ℕ)
  (q : Equiv.Perm (Fin (∑ i : Fin (m + 1), (k i.succ + 1))))
  (π : ∀ i, Block F (n i + 1))

private theorem leadingTailOrder_one : leadingTailOrder k 1 = 1 := by
  apply Equiv.ext
  intro j
  obtain ⟨i | i, rfl⟩ := (leadingSegmentPositions k).surjective j
  · exact leadingTailOrder_inl k 1 i
  · exact leadingTailOrder_inr k 1 i

set_option maxHeartbeats 2600000 in
private theorem leadingTarget_eq (μ : Fin (m + 2) → ℂ) :
    let C := leadingCoarseShape n k
    let R := leadingRefinement n k q
    let σ := leadingInnerReversal n k q
    let δ := leadingInnerBlocks n k q π
    let v := leadingInnerParameter n k q μ
    let T := fun i => permutedShape (R i) (σ i)
    let B := segmentShape n k
    let w := segmentReversal k
    inducedKFinite (flattenedBlocks (B := C) (S := T) (fun i => permutedBlocks (σ i) (δ i)))
        (complexRefinedParameter C T (fun i => permutedParameter (σ i) (v i)) 0) =
      inducedKFinite (permutedBlocks (B := B) w (segmentBlocks (n := n) k π))
        (permutedParameter (B := B) w (segmentParameter k μ)) := by
  intro C R σ δ v T B w
  let p := leadingTailOrder k q
  obtain ⟨hB, hδ, ht⟩ := leadingFlattenedData n k q π μ
  have hw := leadingInternalPermutation n k q
  let target (ρ : Equiv.Perm (Fin B.length)) :=
    inducedKFinite (permutedBlocks (B := B) ρ (segmentBlocks (n := n) k π))
      (permutedParameter (B := B) ρ (segmentParameter k μ))
  have hcancel : target ((w * p) * p⁻¹) = target w := by
    rw [mul_assoc, mul_inv_cancel, mul_one]
  exact (internalTarget_eq C R σ δ v 0).trans ((permutedCarrier_congr hB hδ ht hw).trans hcancel)

variable [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 1200000 in
private theorem leadingInnerBlocks_discrete
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) :
    ∀ i j, ((leadingInnerBlocks n k q π i) j).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock S ((leadingInnerBlocks n k q π i) j) x := by
  intro i j
  fin_cases i
  · exact hπ 0
  · exact hπ ((segmentPosition (k ∘ Fin.succ)).symm (q j)).1.succ

set_option maxHeartbeats 5500000 in
/-- Equality of the leading and tail ranges lifts to the fine normalized values. -/
def DiscreteSeriesLeadingShuffleFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin (m + 2) → ℕ)
    (q : Equiv.Perm (Fin (∑ i : Fin (m + 1), (k i.succ + 1))))
    (π : ∀ i, Block F (n i + 1)) (μ : Fin (m + 2) → ℂ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    let B := segmentShape n k
    let p := leadingTailOrder k q
    let t := segmentParameter k μ
    let δ := segmentBlocks (n := n) k π
    let C := leadingCoarseShape n k
    let R := leadingRefinement n k q
    let T := leadingRefinement n k 1
    let σ := leadingInnerReversal n k q
    let τ := leadingInnerReversal n k 1
    let v := leadingInnerParameter n k q μ
    let u := leadingInnerParameter n k 1 μ
    let δR := leadingInnerBlocks n k q π
    let δT := leadingInnerBlocks n k 1 π
    ∀ A D (Q : ∀ i, InternalRefinementMap (B := C) (R := R) σ δR v i)
      (P : ∀ i, InternalRefinementMap (B := C) (R := T) τ δT u i),
      IsNormalizedValue S a (B := permutedShape B p⁻¹) (segmentReversal k * p)
        (permutedBlocks (B := B) p⁻¹ δ) (permutedParameter (B := B) p⁻¹ t) A →
      IsNormalizedValue S a (B := B) (segmentReversal k) δ t D →
      (∀ i, IsNormalizedValue S a (B := R i) (σ i) (δR i) (v i) (Q i)) →
      (∀ i, IsNormalizedValue S a (B := T i) (τ i) (δT i) (u i) (P i)) →
      inducedFunctionRange (Q (0 : Fin 2)) = inducedFunctionRange (P (0 : Fin 2)) →
      inducedFunctionRange (Q (1 : Fin 2)) = inducedFunctionRange (P (1 : Fin 2)) →
      inducedFunctionRange A = inducedFunctionRange D

set_option maxHeartbeats 5500000 in
private theorem leadingShuffle_of_spectatorShuffle (h : DiscreteSeriesSpectatorShuffleFor F S) :
    DiscreteSeriesLeadingShuffleFor F S := by
  intro a m n k q π μ hπ B p t δ C R T σ τ v u δR δT A D Q P hA hD hQ hP hHead hTail
  have hp : leadingTailOrder k 1 = 1 := leadingTailOrder_one k
  obtain ⟨hRB, hRδ, hRv⟩ := leadingFlattenedData n k q π μ
  obtain ⟨hTB, hTδ, hTu⟩ := leadingFlattenedData n k 1 π μ
  have hw := leadingInternalPermutation n k q
  have hz := leadingInternalPermutation n k 1
  rw [hp, mul_one] at hz
  rw [hp] at hTB hTδ hTu
  obtain ⟨A', hA', hAr⟩ := exists_normalizedValue_relabel (B := permutedShape B p⁻¹)
    (B' := C.flatten R) (π' := flattenedBlocks (B := C) (S := R) δR)
    (t' := complexRefinedParameter C R v 0) hRB hRδ hRv hw hA
  obtain ⟨D', hD', hDr⟩ := exists_normalizedValue_relabel (B := B)
    (B' := C.flatten T) (π' := flattenedBlocks (B := C) (S := T) δT)
    (t' := complexRefinedParameter C T u 0) hTB hTδ hTu hz hD
  have hLocal (i : Fin 2) : inducedFunctionRange (Q i) = inducedFunctionRange (P i) := by
    fin_cases i
    · exact hHead
    · exact hTail
  have hEq : inducedFunctionRange A' = inducedFunctionRange D' :=
    h a _ C R T σ τ δR δT (leadingInnerBlocks_discrete n k q π hπ)
      (leadingInnerBlocks_discrete n k 1 π hπ) 0 v u A' D' Q P hA' hD' hQ hP
      ((leadingTarget_eq n k q π μ).trans (leadingTarget_eq n k 1 π μ).symm) hLocal
  exact hAr.symm.trans (hEq.trans hDr)

/-- The lift of the inner range comparison over ℝ and ℂ. -/
def DiscreteSeriesLeadingShuffleStatement : Prop :=
  DiscreteSeriesLeadingShuffleFor ℝ realParameterSystem ∧
    DiscreteSeriesLeadingShuffleFor ℂ complexParameterSystem

theorem discreteSeriesLeadingShuffle : DiscreteSeriesLeadingShuffleStatement :=
  ⟨leadingShuffle_of_spectatorShuffle discreteSeriesSpectatorShuffle.1,
    leadingShuffle_of_spectatorShuffle discreteSeriesSpectatorShuffle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
