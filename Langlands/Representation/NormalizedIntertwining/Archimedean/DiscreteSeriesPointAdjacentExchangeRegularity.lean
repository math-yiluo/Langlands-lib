import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteInversionHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedSegmentImageProof

/-! # Regularity for interval exchanges in the suffix induction -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open private exchangeAdjacentIntervals_inversions from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixExchange
open private intervalRefinementLabel_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalRefinement
open private reverseInterval_supported singletonExchange_supported intervalInnerPermutation_product from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The right segment is decreasing in real part and every entry of the band
on its left has real part at least as large as every real part in the segment. -/
def IntervalExchangeOrder {r : ℕ} (start left right : ℕ) (s : Fin r → ℂ) : Prop :=
  (∀ i j : Fin r, start + left ≤ i.val → j.val < start + left + right →
    i < j → (s j).re ≤ (s i).re) ∧
  ∀ i j : Fin r, start ≤ i.val → i.val < start + left →
    start + left ≤ j.val → j.val < start + left + right → (s j).re ≤ (s i).re

private theorem reverseInterval_inversions {r : ℕ} (start len : ℕ) (h : start + len ≤ r)
    (i j : Fin r) :
    (i, j) ∈ permutationInversions r (reverseInterval start len h) ↔
      i < j ∧ start ≤ i.val ∧ j.val < start + len := by
  rw [mem_permutationInversions_iff]
  simp only [Fin.lt_def, reverseInterval_apply_val]
  split_ifs <;> omega

private theorem exchangeAdjacentIntervals_inv {r : ℕ} (start left right : ℕ)
    (h : start + left + right ≤ r) :
    (exchangeAdjacentIntervals start left right h)⁻¹ =
      exchangeAdjacentIntervals start right left (by omega) := by
  ext j
  rfl

/-- The inversion bounds for the reversal, the exchange in both orders, and
the reversal at the new position. -/
theorem intervalExchange_inversion_nonneg {N : ℕ} {B : BlockShape N}
    (start left right : ℕ) (h : start + left + right ≤ B.length) (s : Fin B.length → ℂ)
    (hs : IntervalExchangeOrder start left right s) :
    let ρ := reverseInterval (start + left) right h
    let σ := exchangeAdjacentIntervals start left right h
    let W := reverseInterval start right (by omega : start + right ≤ B.length)
    (∀ p ∈ permutationInversions B.length ρ, 0 ≤ (s p.1 - s p.2).re) ∧
    (∀ p ∈ permutationInversions B.length σ, 0 ≤ (s p.1 - s p.2).re) ∧
    (∀ p ∈ permutationInversions B.length σ,
      0 ≤ (permutedParameter (B := B) ρ s p.1 - permutedParameter (B := B) ρ s p.2).re) ∧
    (∀ p ∈ permutationInversions B.length W,
      0 ≤ (permutedParameter (B := B) σ s p.1 - permutedParameter (B := B) σ s p.2).re) := by
  intro ρ σ W
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ hp
    obtain ⟨hij, hi, hj⟩ := (reverseInterval_inversions _ _ h i j).mp hp
    exact sub_nonneg.mpr (hs.1 i j hi hj hij)
  · rintro ⟨i, j⟩ hp
    obtain ⟨⟨hi, hi'⟩, hj, hj'⟩ := (exchangeAdjacentIntervals_inversions _ _ _ h i j).mp hp
    exact sub_nonneg.mpr (hs.2 i j hi hi' hj hj')
  · rintro ⟨i, j⟩ hp
    obtain ⟨⟨hi, hi'⟩, hj, hj'⟩ := (exchangeAdjacentIntervals_inversions _ _ _ h i j).mp hp
    change 0 ≤ (s (ρ⁻¹ i) - s (ρ⁻¹ j)).re
    rw [Complex.sub_re, sub_nonneg]
    have hri : (ρ⁻¹ i).val = i.val := by
      change (reverseInterval (start + left) right h i).val = i.val
      rw [reverseInterval_apply_val, ite_eq_right (by omega)]
    have hrj : (ρ⁻¹ j).val = start + left + (start + left + right - 1 - j.val) := by
      change (reverseInterval (start + left) right h j).val = _
      rw [reverseInterval_apply_val, ite_eq_left ⟨hj, hj'⟩]
    exact hs.2 _ _ (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨i, j⟩ hp
    obtain ⟨hij, hi, hj⟩ := (reverseInterval_inversions _ _ (by omega) i j).mp hp
    have hij' : i.val < j.val := hij
    change 0 ≤ (s (σ⁻¹ i) - s (σ⁻¹ j)).re
    rw [Complex.sub_re, sub_nonneg]
    have hσinv (l : Fin B.length) (hl : start ≤ l.val ∧ l.val < start + right) :
        (σ⁻¹ l).val = l.val + left := by
      change ((exchangeAdjacentIntervals start left right h)⁻¹ l).val = _
      rw [exchangeAdjacentIntervals_inv, exchangeAdjacentIntervals_apply_val,
        ite_eq_left hl]
    have hri := hσinv i ⟨hi, by omega⟩
    have hrj := hσinv j ⟨by omega, hj⟩
    exact hs.1 _ _ (by omega) (by omega) (show (σ⁻¹ i).val < (σ⁻¹ j).val by omega)

section InnerInversions

variable {N : ℕ} {B : BlockShape N} {start extra : ℕ} (g : start + (extra + 1) ≤ B.length)
  (w : Equiv.Perm (Fin B.length))
  (hw : ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → w j = j)

private theorem intervalInverse_label
    (i : Fin (intervalCoarseShape B g).length) (j : Fin ((intervalRefinement B g) i).length) :
    intervalRefinementLabel B g ⟨i, (intervalInnerPermutation B g w hw i)⁻¹ j⟩ =
      w⁻¹ (intervalRefinementLabel B g ⟨i, j⟩) := by
  apply w.injective
  let τ := intervalInnerPermutation B g w hw i
  calc
    w (intervalRefinementLabel B g ⟨i, τ⁻¹ j⟩) =
        intervalRefinementLabel B g ⟨i, τ (τ⁻¹ j)⟩ :=
      (intervalInnerPermutation_label B g w hw i (τ⁻¹ j)).symm
    _ = intervalRefinementLabel B g ⟨i, j⟩ :=
      congrArg (fun p => intervalRefinementLabel B g ⟨i, p⟩) (τ.apply_symm_apply j)
    _ = w (w⁻¹ (intervalRefinementLabel B g ⟨i, j⟩)) := (w.apply_symm_apply _).symm

private theorem intervalInner_inversion_nonneg (t : Fin B.length → ℂ)
    (ht : ∀ p ∈ permutationInversions B.length w, 0 ≤ (t p.1 - t p.2).re)
    (i : Fin (intervalCoarseShape B g).length) :
    ∀ p ∈ permutationInversions ((intervalRefinement B g) i).length (intervalInnerPermutation B g w hw i),
      0 ≤ (t (intervalRefinementLabel B g ⟨i, p.1⟩) - t (intervalRefinementLabel B g ⟨i, p.2⟩)).re := by
  rintro ⟨j, k⟩ hp
  obtain ⟨hjk, hwkj⟩ := (mem_permutationInversions_iff _ _ _).mp hp
  have hlt (p q : Fin ((intervalRefinement B g) i).length) (hpq : p < q) :
      intervalRefinementLabel B g ⟨i, p⟩ < intervalRefinementLabel B g ⟨i, q⟩ := by
    change (intervalRefinementLabel B g ⟨i, p⟩).val < (intervalRefinementLabel B g ⟨i, q⟩).val
    rw [intervalRefinementLabel_val, intervalRefinementLabel_val]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left hpq _) _
  refine ht (intervalRefinementLabel B g ⟨i, j⟩, intervalRefinementLabel B g ⟨i, k⟩) ?_
  rw [mem_permutationInversions_iff]
  refine ⟨hlt j k hjk, ?_⟩
  rw [← intervalInnerPermutation_label B g w hw, ← intervalInnerPermutation_label B g w hw]
  exact hlt _ _ hwkj

end InnerInversions

section RegularValues

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Nonnegative real inversion differences give a normalized value at the parameter. -/
theorem exists_normalizedValue_of_nonnegativeInversions
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    {N : ℕ} {B : BlockShape N} (a : Fˣ) (π : Blocks F B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (w : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ p ∈ permutationInversions B.length w, 0 ≤ (s p.1 - s p.2).re) :
    ∃ A, IsNormalizedValue S a w π s A := by
  obtain ⟨P, hP, hPs⟩ := hH a N B π hπ w s
    (fun p hp => lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (hs p hp))
  exact ⟨P.value s, P, hP, hPs, rfl⟩

/-- The local range condition for the two paths exchanging a singleton with
its right segment. Only the block containing these entries enters the condition. -/
def AdjacentSegmentLocalRangeAt (S : ParameterSystem F) {N : ℕ} {B : BlockShape N}
    (a : Fˣ) (π : Blocks F B) (start len : ℕ) (h : start + 1 + len ≤ B.length) (t : Fin B.length → ℂ) : Prop :=
  let g : start + (len + 1) ≤ B.length := by omega
  let C := intervalCoarseShape B g
  let R := intervalRefinement B g
  let i₀ : Fin C.length := ⟨start, by change start < B.length - len; omega⟩
  let ρ := reverseInterval (start + 1) len h
  let σ := exchangeAdjacentIntervals start 1 len h
  let W := reverseInterval start len (by omega : start + len ≤ B.length)
  let ρ' := intervalInnerPermutation B g ρ (reverseInterval_supported h (by omega) (by omega))
  let σ' := intervalInnerPermutation B g σ (singletonExchange_supported (B := B) h)
  let W' := intervalInnerPermutation B g W
    (reverseInterval_supported (by omega : start + len ≤ B.length) le_rfl (by omega))
  let δ := intervalInnerBlocks B g π
  let v := intervalInnerParameter B g t 0
  let T := fun i => permutedShape (R i) (σ' i)
  let ε := fun i => permutedBlocks (σ' i) (δ i)
  let u := fun i => permutedParameter (σ' i) (v i)
  let α := fun i => σ' i * ρ' i
  ∀ (E : InternalRefinementMap σ' δ v i₀)
    (Q : InternalRefinementMap (R := T) W' ε u i₀),
    IsNormalizedValue S a (σ' i₀) (δ i₀) (v i₀) E →
    IsNormalizedValue S a (B := T i₀) (W' i₀) (ε i₀) (u i₀) Q →
      Function.Surjective E.val ∨
        ∃ (L : BlockShape (C.size i₀)) (J : Blocks F L) (x : Fin L.length → ℂ)
          (H : InducedMap J x (permutedBlocks (α i₀) (δ i₀)) (permutedParameter (α i₀) (v i₀))),
          Function.Injective H.val ∧ inducedFunctionRange H = inducedFunctionRange Q ∧
            IsIrreducibleGKModule (inducedRep J x) (inducedLie J x)

/-- The singleton exchange range comparison with regularity obtained from the
real ordering of the active entries. -/
def DiscreteSeriesOrderedAdjacentSegmentExchangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (start len : ℕ) (h : start + 1 + len ≤ B.length) (t : Fin B.length → ℂ),
    IntervalExchangeOrder start 1 len t →
    AdjacentSegmentLocalRangeAt S a π start len h t →
    let ρ := reverseInterval (start + 1) len h
    let σ := exchangeAdjacentIntervals start 1 len h
    let W := reverseInterval start len (by omega : start + len ≤ B.length)
    ∀ (A : InducedMap π t (permutedBlocks ρ π) (permutedParameter ρ t))
      (D : InducedMap (permutedBlocks ρ π) (permutedParameter ρ t)
        (permutedBlocks (B := permutedShape B ρ) σ (permutedBlocks ρ π))
        (permutedParameter (B := permutedShape B ρ) σ (permutedParameter ρ t)))
      (V : InducedMap (permutedBlocks σ π) (permutedParameter σ t)
        (permutedBlocks (B := permutedShape B σ) W (permutedBlocks σ π))
        (permutedParameter (B := permutedShape B σ) W (permutedParameter σ t))),
      IsNormalizedValue S a ρ π t A →
      IsNormalizedValue S a (B := permutedShape B ρ) σ (permutedBlocks ρ π) (permutedParameter ρ t) D →
      IsNormalizedValue S a (B := permutedShape B σ) W (permutedBlocks σ π) (permutedParameter σ t) V →
      Set.range (fun f => (D.val (A.val f) : GeneralLinear N F → ℂ)) = inducedFunctionRange V

set_option maxHeartbeats 8000000 in
private theorem orderedAdjacentExchange_of_inversionHolomorphy
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hX : DiscreteSeriesAdjacentSegmentExchangeFor F S) :
    DiscreteSeriesOrderedAdjacentSegmentExchangeFor F S := by
  intro a N B π hπ start len h t ht hlocal ρ σ W A D V hA hD hV
  let g : start + (len + 1) ≤ B.length := by omega
  let C := intervalCoarseShape B g
  let R := intervalRefinement B g
  let i₀ : Fin C.length := ⟨start, by change start < B.length - len; omega⟩
  have hρ := reverseInterval_supported (start := start) (extra := len) h (by omega) (by omega)
  have hσ := singletonExchange_supported (B := B) h
  have hW := reverseInterval_supported (start := start) (extra := len)
    (by omega : start + len ≤ B.length) le_rfl (by omega)
  have hprod (j : Fin B.length) (hj : ¬ (start ≤ j.val ∧ j.val < start + (len + 1))) :
      (σ * ρ) j = j := by
    change σ (ρ j) = j
    rw [hρ j hj, hσ j hj]
  let ρ' := intervalInnerPermutation B g ρ hρ
  let σ' := intervalInnerPermutation B g σ hσ
  let W' := intervalInnerPermutation B g W hW
  let α := fun i => σ' i * ρ' i
  let δ := intervalInnerBlocks B g π
  let v := intervalInnerParameter B g t 0
  have hδ (i : Fin C.length) (j : Fin (R i).length) :
      ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x :=
    hπ (intervalRefinementLabel B g ⟨i, j⟩)
  obtain ⟨htρ, htσ, htD, htV⟩ := intervalExchange_inversion_nonneg start 1 len h t ht
  have htU := inversion_real_nonneg_mul (B := B) ρ σ t htρ htD
  let reg {n : ℕ} {D : BlockShape n} := exists_normalizedValue_of_nonnegativeInversions hH (B := D) a
  obtain ⟨U, hU⟩ := reg π hπ (σ * ρ) t htU
  have hparam (i : Fin C.length) (j : Fin (R i).length) :
      v i j = t (intervalRefinementLabel B g ⟨i, j⟩) := sub_zero _
  have hρv (i : Fin C.length) (j : Fin (R i).length) :
      permutedParameter (ρ' i) (v i) j = permutedParameter (B := B) ρ t
        (intervalRefinementLabel B g ⟨i, j⟩) :=
    (hparam i ((ρ' i)⁻¹ j)).trans (congrArg t (intervalInverse_label g ρ hρ i j))
  have hσv (i : Fin C.length) (j : Fin (R i).length) :
      permutedParameter (σ' i) (v i) j = permutedParameter (B := B) σ t
        (intervalRefinementLabel B g ⟨i, j⟩) :=
    (hparam i ((σ' i)⁻¹ j)).trans (congrArg t (intervalInverse_label g σ hσ i j))
  have hvals (i : Fin C.length) :
      ∃ P, IsNormalizedValue S a (α i) (δ i) (v i) P := by
    refine reg (δ i) (hδ i) (α i) (v i) ?_
    intro p hp
    have hα := intervalInnerPermutation_product g σ ρ (σ * ρ) rfl hσ hρ hprod i
    change p ∈ permutationInversions (R i).length (σ' i * ρ' i) at hp
    rw [hα] at hp
    simpa only [hparam] using intervalInner_inversion_nonneg g (σ * ρ) hprod t htU i p hp
  choose P hP using hvals
  have hlast (i : Fin C.length) :
      ∃ Q, IsNormalizedValue S a (B := permutedShape (R i) (σ' i)) (W' i)
        (permutedBlocks (σ' i) (δ i)) (permutedParameter (σ' i) (v i)) Q := by
    refine reg (permutedBlocks (σ' i) (δ i)) (fun j => hδ i ((σ' i)⁻¹ j))
      (W' i) (permutedParameter (σ' i) (v i)) ?_
    intro p hp
    rw [hσv, hσv]
    exact intervalInner_inversion_nonneg g W hW (permutedParameter (B := B) σ t) htV i p hp
  choose Q hQ using hlast
  obtain ⟨A₀, hA₀⟩ := reg (δ i₀) (hδ i₀) (ρ' i₀) (v i₀) (fun p hp => by
    rw [hparam, hparam]
    exact intervalInner_inversion_nonneg g ρ hρ t htρ i₀ p hp)
  obtain ⟨D₀, hD₀⟩ := reg (permutedBlocks (ρ' i₀) (δ i₀)) (fun j => hδ i₀ ((ρ' i₀)⁻¹ j))
    (σ' i₀) (permutedParameter (ρ' i₀) (v i₀)) (fun p hp => by
      rw [hρv, hρv]
      exact intervalInner_inversion_nonneg g σ hσ (permutedParameter (B := B) ρ t) htD i₀ p hp)
  obtain ⟨E₀, hE₀⟩ := reg (δ i₀) (hδ i₀) (σ' i₀) (v i₀) (fun p hp => by
    rw [hparam, hparam]
    exact intervalInner_inversion_nonneg g σ hσ t htσ i₀ p hp)
  exact hX a N B π hπ start len h t A D U V P Q A₀ D₀ E₀ hA hD hU hV hP hQ hA₀ hD₀ hE₀
    (hlocal E₀ (Q i₀) hE₀ (hQ i₀))

end RegularValues

/-- The ordered adjacent exchange criterion over both archimedean fields. -/
def DiscreteSeriesOrderedAdjacentSegmentExchangeStatement : Prop :=
  DiscreteSeriesOrderedAdjacentSegmentExchangeFor ℝ realParameterSystem ∧
    DiscreteSeriesOrderedAdjacentSegmentExchangeFor ℂ complexParameterSystem

theorem discreteSeriesOrderedAdjacentSegmentExchange : DiscreteSeriesOrderedAdjacentSegmentExchangeStatement :=
  ⟨orderedAdjacentExchange_of_inversionHolomorphy realDiscreteInversionHolomorphy
      discreteSeriesAdjacentSegmentExchange.1,
    orderedAdjacentExchange_of_inversionHolomorphy discreteSeriesInversionHalfPlane.1
      discreteSeriesAdjacentSegmentExchange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
