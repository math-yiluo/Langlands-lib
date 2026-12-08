import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffix
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction

/-!
# The chain of suffix extractions

The suffix stages of MW §I.8(ii) adjoin entries of a chosen segment in
increasing order of their real exponents. The empty suffix gives the identity.
When the chosen segment has maximal upper endpoint, the full suffix appears
in reverse order at the start of the resulting tuple.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

/-- The position in the fine source of a specified entry of one segment. -/
def segmentSuffixEntry (k : Fin m → ℕ) (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (i : Fin m) (d : Fin (k i + 1)) : Fin (∑ i, (k i + 1)) :=
  u⁻¹ (segmentPosition k ⟨i, d⟩)

/-- The fine-source positions of the entries from `d` to the end of segment `i`. -/
def segmentSuffixEntries (k : Fin m → ℕ) (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (i : Fin m) (d : ℕ) : Finset (Fin (∑ i, (k i + 1))) :=
  (Finset.univ.filter fun j : Fin (k i + 1) => d ≤ j.val).image (segmentSuffixEntry k u i)

/-- The permutation extracting the suffix starting at index `d`. The cut
retains the entries whose exponents are at least one above the new entry. -/
def segmentSuffixStage (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (d : ℕ) :
    Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  segmentSuffixPosition
    (segmentSuffixCut (fun p => (segmentParameter k μ (u p)).re)
      ((μ i).re + (k i : ℝ) / 2 - (d : ℝ) + 1))
    (segmentSuffixEntries k u i d)

private theorem segmentSuffixEntries_step (k : Fin m → ℕ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (d : Fin (k i + 1)) :
    segmentSuffixEntries k u i d.val =
      insert (segmentSuffixEntry k u i d) (segmentSuffixEntries k u i (d.val + 1)) := by
  have h : (Finset.univ.filter fun j : Fin (k i + 1) => d.val ≤ j.val) =
      insert d (Finset.univ.filter fun j : Fin (k i + 1) => d.val + 1 ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases he : j.val = d.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | hj)
      · exact le_rfl
      · omega
  simp only [segmentSuffixEntries, h, Finset.image_insert]

private theorem segmentSuffixEntry_re (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (d : Fin (k i + 1)) :
    (segmentParameter k μ (u (segmentSuffixEntry k u i d))).re =
      (μ i).re + (k i : ℝ) / 2 - d.val := by
  have h : u (segmentSuffixEntry k u i d) = segmentPosition k ⟨i, d⟩ :=
    u.apply_symm_apply _
  rw [h, segmentParameter, Equiv.symm_apply_apply, Complex.add_re, Complex.ofReal_re]
  ring

private theorem segmentSuffixPosition_empty {r : ℕ} (cut : ℕ) :
    segmentSuffixPosition (r := r) cut ∅ = 1 := by
  change (Tuple.sort fun j : Fin r =>
    if j.val < cut then j.val
    else if j ∈ (∅ : Finset (Fin r)) then 2 * r - j.val else 2 * r + j.val + 1)⁻¹ = 1
  simp only [Finset.notMem_empty, ite_false, inv_eq_one]
  apply Tuple.sort_eq_refl_iff_monotone.mpr
  intro i j hij
  have h : i.val ≤ j.val := hij
  dsimp only
  split_ifs <;> omega

theorem segmentSuffixStage_empty (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) :
    segmentSuffixStage k μ u i (k i + 1) = 1 := by
  have h : segmentSuffixEntries k u i (k i + 1) = ∅ := by
    unfold segmentSuffixEntries
    rw [Finset.filter_false_of_mem]
    · simp
    · intro d _
      exact d.isLt.not_ge
  rw [segmentSuffixStage, h, segmentSuffixPosition_empty]

/-- No prefix is retained after extracting a segment whose upper endpoint is maximal. -/
theorem segmentSuffixStage_zero (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m)
    (hi : ∀ j, (μ j).re + (k j : ℝ) / 2 ≤ (μ i).re + (k i : ℝ) / 2) :
    segmentSuffixStage k μ u i 0 =
      segmentSuffixPosition 0 (Finset.univ.image (segmentSuffixEntry k u i)) := by
  let e := (μ i).re + (k i : ℝ) / 2
  have hcut : segmentSuffixCut (fun p => (segmentParameter k μ (u p)).re) (e + 1) = 0 := by
    unfold segmentSuffixCut
    rw [Finset.filter_false_of_mem]
    · simp
    · intro p _ hp
      let a := (segmentPosition k).symm (u p)
      have ha := hi a.1
      have hpos : 0 ≤ (a.2.val : ℝ) := Nat.cast_nonneg _
      change e + 1 ≤ (segmentParameter k μ (u p)).re at hp
      simp only [segmentParameter, Complex.add_re, Complex.ofReal_re] at hp
      change e + 1 ≤ (k a.1 : ℝ) / 2 - a.2.val + (μ a.1).re at hp
      change (μ a.1).re + (k a.1 : ℝ) / 2 ≤ e at ha
      linarith
  simpa [segmentSuffixStage, segmentSuffixEntries, e] using
    congrArg (fun c => segmentSuffixPosition c (Finset.univ.image (segmentSuffixEntry k u i))) hcut

/-- For a cut of length zero, the permutation lists the chosen indices in
reverse order and then the remaining indices in their original order. -/
theorem segmentSuffixPosition_zero_lt_iff {r : ℕ} (chosen : Finset (Fin r)) (p q : Fin r) :
    segmentSuffixPosition 0 chosen p < segmentSuffixPosition 0 chosen q ↔
      (p ∈ chosen ∧ q ∉ chosen) ∨
      (p ∈ chosen ∧ q ∈ chosen ∧ q < p) ∨
      (p ∉ chosen ∧ q ∉ chosen ∧ p < q) := by
  let key (j : Fin r) := if j ∈ chosen then 2 * r - j.val else 2 * r + j.val + 1
  have hpos : segmentSuffixPosition 0 chosen = (Tuple.sort key)⁻¹ := by
    change (Tuple.sort fun j : Fin r =>
      if j.val < 0 then j.val
      else if j ∈ chosen then 2 * r - j.val else 2 * r + j.val + 1)⁻¹ = _
    simp [key]
  have hinj : Function.Injective key := by
    intro a b hab
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    unfold key at hab
    split_ifs at hab <;> omega
  have hmono : StrictMono (key ∘ Tuple.sort key) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp (Tuple.sort _).injective)
  have hlt : segmentSuffixPosition 0 chosen p < segmentSuffixPosition 0 chosen q ↔ key p < key q := by
    rw [hpos]
    simpa [Function.comp_def] using
      (hmono.lt_iff_lt (a := (Tuple.sort key)⁻¹ p) (b := (Tuple.sort key)⁻¹ q)).symm
  rw [hlt]
  have hp : p.val < r := p.isLt
  have hq : q.val < r := q.isLt
  have hpSub : 2 * r - p.val + p.val = 2 * r := Nat.sub_add_cancel (by omega)
  have hqSub : 2 * r - q.val + q.val = 2 * r := Nat.sub_add_cancel (by omega)
  by_cases hp' : p ∈ chosen
  · by_cases hq' : q ∈ chosen
    · simpa only [key, hp', hq', ite_true, not_true_eq_false, true_and,
        and_false, false_and, false_or, or_false, Fin.lt_def] using
        (show 2 * r - p.val < 2 * r - q.val ↔ q.val < p.val by omega)
    · simp [key, hp', hq']
      omega
  · by_cases hq' : q ∈ chosen
    · simp [key, hp', hq']
      omega
    · simp only [key, hp', hq', ite_false, not_false_eq_true, false_and, false_or, true_and,
        Fin.lt_def]
      omega

/-- Each transition in the suffix induction lies in the closed inversion cone
at a parameter whose fine source is weakly decreasing in real part. -/
theorem segmentSuffixStage_transition_nonneg (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (d : Fin (k i + 1))
    (horder : Antitone fun j => (segmentParameter k μ (u j)).re)
    {p : Fin (∑ j, (k j + 1)) × Fin (∑ j, (k j + 1))} :
    let old := segmentSuffixStage k μ u i (d.val + 1)
    let new := segmentSuffixStage k μ u i d.val
    p ∈ permutationInversions _ (new * old⁻¹) →
    0 ≤ (segmentParameter k μ (u (old⁻¹ p.1)) -
      segmentParameter k μ (u (old⁻¹ p.2))).re := by
  let lam := fun j => segmentParameter k μ (u j)
  let e := segmentSuffixEntry k u i d
  let C := segmentSuffixEntries k u i (d.val + 1)
  let level := fun j => (lam j).re
  have he : level e = (μ i).re + (k i : ℝ) / 2 - d.val := segmentSuffixEntry_re k μ u i d
  have hold : segmentSuffixStage k μ u i (d.val + 1) =
      segmentSuffixPosition (segmentSuffixCut level (level e)) C := by
    unfold segmentSuffixStage
    congr 2
    rw [he, Nat.cast_add, Nat.cast_one]
    ring
  have hnew : segmentSuffixStage k μ u i d.val =
      segmentSuffixPosition (segmentSuffixCut level (level e + 1)) (insert e C) := by
    rw [segmentSuffixStage, segmentSuffixEntries_step]
    change segmentSuffixPosition (segmentSuffixCut level _) (insert e C) = _
    rw [he]
  dsimp only
  rw [hold, hnew]
  exact segmentSuffixStep_inversion_nonneg (head := e) (chosen := C) horder

/-- Over a tempered fine source, each suffix transition gives a regular
restricted normalized operator at a decreasing source parameter. -/
def DiscreteSeriesSuffixStageRegularityFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (x : Fin m → ℝ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ)
      (i : Fin m) (d : Fin (k i + 1)),
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t j => t j + ((x j + (k j : ℝ) / 2 : ℝ) : ℂ)
    let B₀ := segmentShape n k
    let B := permutedShape B₀ u⁻¹
    let ρ := permutedBlocks (B := B₀) u⁻¹ (segmentBlocks k π)
    let lam := fun t => permutedParameter (B := B₀) u⁻¹ (segmentParameter k (μ t))
    let old := segmentSuffixStage k (μ s) u i (d.val + 1)
    let new := segmentSuffixStage k (μ s) u i d.val
    let B₁ := permutedShape B old
    let ρ₁ := permutedBlocks (B := B) old ρ
    let lam₁ := fun t => permutedParameter (B := B) old (lam t)
    Antitone (fun j => (lam s j).re) →
    IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := B₁) (new * old⁻¹) ρ₁) lam₁) s

private theorem suffixStage_restrictedHolomorphicAt {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hT : TemperedHolomorphyOnClosedCone S)
    {c : Fˣ} {N : ℕ} {B : BlockShape N} {ρ : Blocks F B}
    (hρ : ∀ j, (ρ j).IsIrreducibleAdmissible ∧ IsTemperedBlock S (ρ j))
    (τ : Equiv.Perm (Fin B.length)) {θ : (Fin m → ℂ) → Fin B.length → ℂ}
    (hθ : Differentiable ℂ θ) (s : Fin m → ℂ)
    (hs : ∀ p ∈ permutationInversions B.length τ, 0 ≤ (θ s p.1 - θ s p.2).re) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation S c τ ρ) θ) s := by
  obtain ⟨P, hP, hPs⟩ := hT c N B ρ hρ τ (θ s) hs
  obtain ⟨Q, hQ, hQs, _⟩ :=
    exists_restricted_regular (IsNormalizedPresentation S c τ ρ) θ hθ P hP s hPs
  exact ⟨Q, hQ, hQs⟩

set_option backward.isDefEq.respectTransparency false in
theorem discreteSeries_suffixStageRegularity {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hT : TemperedHolomorphyOnClosedCone S) :
    DiscreteSeriesSuffixStageRegularityFor F S := by
  intro c m n k π hπ x u s i d μ B₀ B ρ lam old new B₁ ρ₁ lam₁ horder
  have hρ₁ (j : Fin B₁.length) : (ρ₁ j).IsIrreducibleAdmissible ∧ IsTemperedBlock S (ρ₁ j) := by
    change Fin (∑ j, (k j + 1)) at j
    exact hπ ((segmentPosition k).symm (u (old⁻¹ j))).1
  have hd : Differentiable ℂ lam₁ := by
    refine differentiable_pi.2 fun j => ?_
    change Fin (∑ j, (k j + 1)) at j
    change Differentiable ℂ (fun t : Fin m → ℂ => segmentParameter k (μ t) (u (old⁻¹ j)))
    simp only [segmentParameter, μ]
    fun_prop
  refine suffixStage_restrictedHolomorphicAt hT (c := c) (B := B₁) (ρ := ρ₁) hρ₁
    (new * old⁻¹) (θ := lam₁) hd s ?_
  intro p hp
  change Fin (∑ j, (k j + 1)) × Fin (∑ j, (k j + 1)) at p
  exact segmentSuffixStage_transition_nonneg k (μ s) u i d horder hp

end Langlands.NormalizedIntertwining.Archimedean
