import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights
import Langlands.Algebra.MultisetOfFn

/-!
# Character exclusion for real translation layers

In the ordering from the heads of the spectral strings, the lowest weights
are weakly decreasing. The list may include a common auxiliary string with
zero weight on both sides of the comparison.
-/

open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.GeneralLinear
open Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter
open Langlands.Classification.SegmentProductCuspidalEmbedding

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open private spectralString negativeWeightSum from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights

variable {n p m r s k : ℕ}

/-- The order is outer positive, inner positive, inner negative, outer negative. -/
abbrev RealSegmentStringIndex (r s : ℕ) := Fin r ⊕ Fin s ⊕ Fin s ⊕ Fin r

/-- Four descending strings, specified by their heads. -/
def realSegmentFourStrings (r s : ℕ) (x y z t : ℝ) : RealSegmentStringIndex r s → ℝ :=
  Sum.elim (fun i => x - i.val) (Sum.elim (fun j => y - j.val)
    (Sum.elim (fun j => z - j.val) (fun i => t - i.val)))

/-- The extremal correction for the outer shift `a` and inner shift `a'`. -/
def realSegmentFourCorrections (r s : ℕ) (a a' : ℝ) : RealSegmentStringIndex r s → ℝ :=
  Sum.elim (fun _ => -a) (Sum.elim (fun _ => -a') (Sum.elim (fun _ => a') (fun _ => a)))

local notation "I" => RealSegmentStringIndex r s
local notation "P" => @Sum.inl (Fin r) (Fin s ⊕ Fin s ⊕ Fin r)
local notation "U" => (fun j : Fin s => (Sum.inr (Sum.inl j) : I))
local notation "V" => (fun j : Fin s => (Sum.inr (Sum.inr (Sum.inl j)) : I))
local notation "M" => (fun i : Fin r => (Sum.inr (Sum.inr (Sum.inr i)) : I))

private theorem fourStringSpectrum (x y z t : ℝ) (w : I → ℝ) :
    (∑ i : I, ({realSegmentFourStrings r s x y z t i + w i} : Multiset ℝ)) =
      spectralString r x (w ∘ P) + (spectralString s y (w ∘ U) +
        (spectralString s z (w ∘ V) + spectralString r t (w ∘ M))) := by
  simp only [RealSegmentStringIndex, Fintype.sum_sum_type, realSegmentFourStrings,
    Sum.elim_inl, Sum.elim_inr, spectralString, ofFn_multiset_eq_sum, Function.comp_apply,
    sub_add_eq_add_sub]

private theorem fourStringCorrection_unique (hr : 0 < r) (hs : 0 < s)
    (b b' t u a a' : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hb : |b - b'| ≤ t - u)
    (ha : 0 ≤ a) (ha' : a' = 0 ∨ a' = a) (w : I → ℝ)
    (hp : Antitone (w ∘ P)) (hup : Antitone (w ∘ U)) (hum : Antitone (w ∘ V))
    (hw : ∀ i, -a ≤ w i ∧ w i ≤ a) (hsum : ∑ i, w i = 0)
    (hbudget : (∑ i, max 0 (-w i)) ≤ r * a + s * a')
    (hspec : (∑ i, ({realSegmentFourStrings r s (b+t+a) (b'+u+a') (b'-u-a') (b-t-a) i + w i} :
        Multiset ℝ)) = ∑ i, ({realSegmentFourStrings r s (b+t) (b'+u) (b'-u) (b-t) i} : Multiset ℝ)) :
    w = realSegmentFourCorrections r s a a' := by
  rw [fourStringSpectrum] at hspec
  have hz := fourStringSpectrum (r := r) (s := s) (b+t) (b'+u) (b'-u) (b-t) 0
  simp only [Pi.zero_apply, add_zero] at hz
  rw [hz] at hspec
  simp only [RealSegmentStringIndex, Fintype.sum_sum_type] at hsum hbudget
  have h := realSegmentTranslationWeights r s hr hs b b' t u a a' hu hut hb ha ha'
    (w ∘ P) (w ∘ M) (w ∘ U) (w ∘ V) hp hup hum
    (fun i => ⟨(hw (P i)).1, (hw (M i)).2⟩) (fun j => (hw (U j)).1)
    (by simp only [negativeWeightSum, Function.comp_apply]; exact le_trans (le_of_eq (by ac_rfl)) hbudget)
    (by simp only [Function.comp_apply]; exact Eq.trans (by ac_rfl) hsum) hspec
  funext i
  rcases i with i | j | j | i
  · exact (h.1 i).1
  · exact (h.2 j).1
  · exact (h.2 j).2
  · exact (h.1 i).2

variable (B : BlockShape n) (c : Fin B.length → ℂ)
  (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (E : RealSegmentStringIndex r s ≃ (Fin n ⊕ Fin k)) (pad : Fin k → ℝ)

/-- Real parts of the shifted parameter before adding the tensor weight,
ordered from the heads of the four strings. -/
def realSegmentStringBase : I → ℝ :=
  (Sum.elim (fun i => (c (blockIndex B i) - rho n i).re) pad) ∘ E

/-- Reindex the occurrence weights, assigning zero to any extra coordinates. -/
def realSegmentStringWeight (v : TranslationTensorIndex n p m) : I → ℝ :=
  (Sum.elim (translationIndexWeight v) (0 : Fin k → ℝ)) ∘ E

local notation "W" => realSegmentStringWeight E
local notation "A" => realSegmentStringBase B c E pad
local notation "χ" => (fun v : TranslationTensorIndex n p m =>
  realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v))

private theorem paddedSpectrum (v : TranslationTensorIndex n p m) :
    (∑ i, ({A i + W v i} : Multiset ℝ)) =
      (List.ofFn (Complex.re ∘ realSegmentTranslationParameter B c v) : Multiset ℝ) +
        ∑ j, ({pad j} : Multiset ℝ) := by
  let f (i : Fin n ⊕ Fin k) : Multiset ℝ :=
    {Sum.elim (fun j => (c (blockIndex B j) - rho n j).re) pad i +
      Sum.elim (translationIndexWeight v) 0 i}
  change (∑ i, f (E i)) = _
  rw [Equiv.sum_comp, Fintype.sum_sum_type, ofFn_multiset_eq_sum]
  simp only [f, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, Function.comp_apply,
    realSegmentTranslationParameter, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    sub_add_eq_add_sub]

/-- Equality with the prescribed extremal character forces the same weight
and hence the same height in every grading. -/
def RealSegmentTranslationLayerExclusionStatement (v v₀ : TranslationTensorIndex n p m)
    (b b' t u a' : ℝ) : Prop :=
  0 < r → 0 < s → 0 ≤ u → u ≤ t → |b - b'| ≤ t - u → (a' = 0 ∨ a' = m) →
  (m : ℝ) * p ≤ r * (m : ℝ) + s * a' →
  A = realSegmentFourStrings r s (b+t+m) (b'+u+a') (b'-u-a') (b-t-m) →
  W v₀ = realSegmentFourCorrections r s m a' →
  Antitone (W v ∘ P) → Antitone (W v ∘ U) → Antitone (W v ∘ V) →
  χ v = χ v₀ → translationIndexWeight v = translationIndexWeight v₀ ∧
    ∀ e : Fin n → ℤ, realSegmentTranslationHeight e v = realSegmentTranslationHeight e v₀

set_option maxHeartbeats 800000 in
theorem realSegmentTranslationLayerExclusion (v v₀ : TranslationTensorIndex n p m)
    (b b' t u a' : ℝ) :
    RealSegmentTranslationLayerExclusionStatement B c σ hσ E pad v v₀ b b' t u a' := by
  intro hr hs hu hut hb ha' hbudget hbase h₀ hp hup hum hχ
  have hperm := (realPairedNormalizedCharacter_eq_iff σ hσ _ _).mp hχ
  have heq : (∑ i, ({A i + W v i} : Multiset ℝ)) = ∑ i, ({A i + W v₀ i} : Multiset ℝ) := by
    rw [paddedSpectrum, paddedSpectrum]
    exact congrArg (· + ∑ j, ({pad j} : Multiset ℝ)) (Multiset.coe_eq_coe.mpr (by
      simpa only [List.map_ofFn] using hperm.map Complex.re))
  have hext : ∀ i, A i + W v₀ i = realSegmentFourStrings r s (b+t) (b'+u) (b'-u) (b-t) i := by
    rw [hbase, h₀]
    rintro (i | j | j | i) <;> simp only [realSegmentFourStrings, realSegmentFourCorrections,
      Sum.elim_inl, Sum.elim_inr] <;> ring
  simp only [hext] at heq
  rw [hbase] at heq
  have hbounds : (∀ i, -(m : ℝ) ≤ translationIndexWeight v i ∧ translationIndexWeight v i ≤ m) ∧
      (∑ i, translationIndexWeight v i) = 0 ∧
      (∑ i, max 0 (-translationIndexWeight v i)) ≤ (m : ℝ) * p :=
    realExteriorTranslationWeightBounds n m p (fun j => (v j).1.val) (fun j => (v j).2.val)
      (fun j => (v j).1.prop) (fun j => (v j).2.prop)
  let w : Fin n ⊕ Fin k → ℝ := Sum.elim (translationIndexWeight v) 0
  have hw : W v = W v₀ := by
    rw [h₀]
    apply fourStringCorrection_unique hr hs b b' t u m a' hu hut hb (by positivity) ha'
      (W v) hp hup hum _ _ _ heq
    · intro i
      change -(m : ℝ) ≤ w (E i) ∧ w (E i) ≤ m
      cases E i with
      | inl j => exact hbounds.1 j
      | inr j => simp [w]
    · change ∑ i, w (E i) = 0
      rw [Equiv.sum_comp, Fintype.sum_sum_type]
      simp [w, hbounds.2.1]
    · change (∑ i, (fun j => max 0 (-w j)) (E i)) ≤ _
      rw [E.sum_comp (fun j => max 0 (-w j)), Fintype.sum_sum_type]
      simpa [w] using hbounds.2.2.trans hbudget
  have hweight : translationIndexWeight v = translationIndexWeight v₀ := by
    funext j
    have h := congrFun hw (E.symm (.inl j))
    simpa [realSegmentStringWeight] using h
  refine ⟨hweight, fun e => ?_⟩
  change (∑ i, (translationIndexWeight v i : ℂ) * (e i : ℂ)).re =
    (∑ i, (translationIndexWeight v₀ i : ℂ) * (e i : ℂ)).re
  rw [hweight]

#check RealSegmentTranslationLayerExclusionStatement
end Langlands.NormalizedIntertwining.Archimedean
