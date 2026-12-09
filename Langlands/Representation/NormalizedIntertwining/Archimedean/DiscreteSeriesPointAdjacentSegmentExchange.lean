import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalRefinement
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalShuffle
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixExchange

/-! # The reversal-shuffle comparison for an adjacent singleton and segment -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {N : ℕ} {B : BlockShape N} {start extra : ℕ} (h : start + (extra + 1) ≤ B.length)

private theorem intervalInnerPermutation_product
    (u v w : Equiv.Perm (Fin B.length)) (hmul : u * v = w)
    (hu : ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → u j = j)
    (hv : ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → v j = j)
    (hw : ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → w j = j)
    (i : Fin (intervalCoarseShape B h).length) :
    intervalInnerPermutation B h u hu i * intervalInnerPermutation B h v hv i =
      intervalInnerPermutation B h w hw i := by
  ext j
  have hl : intervalRefinementLabel B h
      ⟨i, intervalInnerPermutation B h u hu i (intervalInnerPermutation B h v hv i j)⟩ =
      intervalRefinementLabel B h ⟨i, intervalInnerPermutation B h w hw i j⟩ := by
    rw [intervalInnerPermutation_label B h u hu, intervalInnerPermutation_label B h v hv,
      intervalInnerPermutation_label B h w hw]
    exact congrArg (fun p : Equiv.Perm (Fin B.length) => p (intervalRefinementLabel B h ⟨i, j⟩)) hmul
  exact congrArg (fun q => q.2.val) ((intervalRefinementLabel B h).injective hl)

set_option maxHeartbeats 1500000 in
private theorem intervalPermutedInducingData {F : Type} [RCLike F]
    (π : Blocks F B) (t : Fin B.length → ℂ)
    (s : Fin (intervalCoarseShape B h).length → ℂ)
    (w : Equiv.Perm (Fin B.length))
    (hw : ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → w j = j) :
    let C := intervalCoarseShape B h
    let R := intervalRefinement B h
    let τ := intervalInnerPermutation B h w hw
    let T := fun i => permutedShape (R i) (τ i)
    let ε := fun i => permutedBlocks (τ i) (intervalInnerBlocks B h π i)
    let u := fun i => permutedParameter (τ i) (intervalInnerParameter B h t s i)
    C.flatten T = permutedShape B w ∧
      HEq (flattenedBlocks ε) (permutedBlocks w π) ∧
        HEq (complexRefinedParameter C T u s) (permutedParameter w t) := by
  intro C R τ T ε u
  let e := C.flattenBlockEquiv T
  let e' := intervalRefinementLabel B h
  have hinv (i : Fin C.length) (j : Fin (R i).length) :
      w⁻¹ (e' ⟨i, j⟩) = e' ⟨i, (τ i)⁻¹ j⟩ := by
    apply w.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← intervalInnerPermutation_label B h w hw]
    change e' ⟨i, j⟩ = e' ⟨i, τ i ((τ i)⁻¹ j)⟩
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hsize (x : Σ i : Fin C.length, Fin (T i).length) :
      (C.flatten T).size (e x) = (permutedShape B w).size (e' x) := by
    rcases x with ⟨i, j⟩
    rw [C.flatten_size_flattenBlockEquiv]
    change B.size (e' ⟨i, (τ i)⁻¹ j⟩) = B.size (w⁻¹ (e' ⟨i, j⟩))
    rw [hinv]
  have hblocks (x : Σ i : Fin C.length, Fin (T i).length) :
      HEq (flattenedBlocks ε (e x)) (permutedBlocks w π (e' x)) := by
    rcases x with ⟨i, j⟩
    change HEq (ε (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2) (π (w⁻¹ (e' ⟨i, j⟩)))
    rw [Equiv.symm_apply_apply, hinv]
    rfl
  have hparam (x : Σ i : Fin C.length, Fin (T i).length) :
      complexRefinedParameter C T u s (e x) = permutedParameter w t (e' x) := by
    rcases x with ⟨i, j⟩
    change s (e.symm (e ⟨i, j⟩)).1 + u (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 =
      t (w⁻¹ (e' ⟨i, j⟩))
    rw [Equiv.symm_apply_apply, hinv]
    change s i + (t (e' ⟨i, (τ i)⁻¹ j⟩) - s i) = t (e' ⟨i, (τ i)⁻¹ j⟩)
    abel
  obtain ⟨_, hshape, hblocks', hparam'⟩ := inducingData_heq_of_labels
    (π := flattenedBlocks ε) (π' := permutedBlocks w π)
    (s := complexRefinedParameter C T u s) (s' := permutedParameter w t)
    e e' (fun _ => rfl) hsize hblocks hparam
  exact ⟨eq_of_heq hshape, hblocks', hparam'⟩

private theorem exists_normalizedValue_relabel {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} {a : Fˣ} {B' : BlockShape N} (hB : B' = B)
    {π : Blocks F B} {π' : Blocks F B'} (hπ : HEq π' π)
    {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ} (ht : HEq t' t)
    {w : Equiv.Perm (Fin B.length)} {w' : Equiv.Perm (Fin B'.length)} (hw : HEq w' w)
    {A : InducedMap π t (permutedBlocks w π) (permutedParameter w t)}
    (hA : IsNormalizedValue S a w π t A) :
    ∃ (A' : InducedMap π' t' (permutedBlocks w' π') (permutedParameter w' t')),
      IsNormalizedValue S a w' π' t' A' ∧ inducedFunctionRange A' = inducedFunctionRange A := by
  subst B'
  cases hπ
  cases ht
  cases hw
  exact ⟨A, hA, rfl⟩

private theorem reverseInterval_supported {offset len : ℕ} (hf : offset + len ≤ B.length)
    (hl : start ≤ offset) (hr : offset + len ≤ start + (extra + 1)) :
    ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → reverseInterval offset len hf j = j := by
  intro j hj
  apply Fin.ext
  rw [reverseInterval_apply_val, ite_eq_right (by omega)]

private theorem singletonExchange_supported (h : start + 1 + extra ≤ B.length) :
    ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) →
      exchangeAdjacentIntervals start 1 extra h j = j := by
  intro j hj
  apply Fin.ext
  rw [exchangeAdjacentIntervals_apply_val, ite_eq_right (by omega), ite_eq_right (by omega)]

end

set_option maxHeartbeats 2500000 in
/-- The exchange of one entry on the left with a segment on the
right carries the reversal range to the new segment position under the local
regular reversal-shuffle criterion. -/
def DiscreteSeriesAdjacentSegmentExchangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (start len : ℕ) (h : start + 1 + len ≤ B.length) (t : Fin B.length → ℂ),
    let g : start + (len + 1) ≤ B.length := by omega
    let C := intervalCoarseShape B g
    let R := intervalRefinement B g
    let i₀ : Fin C.length := ⟨start, by change start < B.length - len; omega⟩
    let ρ := reverseInterval (start + 1) len h
    let σ := exchangeAdjacentIntervals start 1 len h
    let W := reverseInterval start len (by omega : start + len ≤ B.length)
    let ρ' := intervalInnerPermutation B g ρ
      (reverseInterval_supported (start := start) (extra := len) h (by omega) (by omega))
    let σ' := intervalInnerPermutation B g σ (singletonExchange_supported (B := B) h)
    let W' := intervalInnerPermutation B g W
      (reverseInterval_supported (start := start) (extra := len) (by omega : start + len ≤ B.length)
        le_rfl (by omega))
    let δ := intervalInnerBlocks B g π
    let v := intervalInnerParameter B g t 0
    let T := fun i => permutedShape (R i) (σ' i)
    let ε := fun i => permutedBlocks (σ' i) (δ i)
    let u := fun i => permutedParameter (σ' i) (v i)
    let α := fun i => σ' i * ρ' i
    ∀ (A : InducedMap π t (permutedBlocks ρ π) (permutedParameter ρ t))
      (D : InducedMap (permutedBlocks ρ π) (permutedParameter ρ t)
        (permutedBlocks (B := permutedShape B ρ) σ (permutedBlocks ρ π))
        (permutedParameter (B := permutedShape B ρ) σ (permutedParameter ρ t)))
      (U : InducedMap π t (permutedBlocks (σ * ρ) π) (permutedParameter (σ * ρ) t))
      (V : InducedMap (permutedBlocks σ π) (permutedParameter σ t)
        (permutedBlocks (B := permutedShape B σ) W (permutedBlocks σ π))
        (permutedParameter (B := permutedShape B σ) W (permutedParameter σ t)))
      (P : ∀ i, InternalRefinementMap (R := R) α δ v i)
      (Q : ∀ i, InternalRefinementMap (R := T) W' ε u i)
      (A₀ : InternalRefinementMap ρ' δ v i₀)
      (D₀ : InternalRefinementMap (R := fun i => permutedShape (R i) (ρ' i))
        σ' (fun i => permutedBlocks (ρ' i) (δ i)) (fun i => permutedParameter (ρ' i) (v i)) i₀)
      (E₀ : InternalRefinementMap σ' δ v i₀),
      IsNormalizedValue S a ρ π t A →
      IsNormalizedValue S a (B := permutedShape B ρ) σ (permutedBlocks ρ π) (permutedParameter ρ t) D →
      IsNormalizedValue S a (σ * ρ) π t U →
      IsNormalizedValue S a (B := permutedShape B σ) W (permutedBlocks σ π) (permutedParameter σ t) V →
      (∀ i, IsNormalizedValue S a (α i) (δ i) (v i) (P i)) →
      (∀ i, IsNormalizedValue S a (B := T i) (W' i) (ε i) (u i) (Q i)) →
      IsNormalizedValue S a (ρ' i₀) (δ i₀) (v i₀) A₀ →
      IsNormalizedValue S a (B := permutedShape (R i₀) (ρ' i₀)) (σ' i₀) (permutedBlocks (ρ' i₀) (δ i₀))
        (permutedParameter (ρ' i₀) (v i₀)) D₀ →
      IsNormalizedValue S a (σ' i₀) (δ i₀) (v i₀) E₀ →
      (Function.Surjective E₀.val ∨
        ∃ (L : BlockShape (C.size i₀)) (J : Blocks F L) (x : Fin L.length → ℂ)
          (H : InducedMap J x (permutedBlocks (α i₀) (δ i₀)) (permutedParameter (α i₀) (v i₀))),
          Function.Injective H.val ∧ inducedFunctionRange H = inducedFunctionRange (Q i₀) ∧
            IsIrreducibleGKModule (inducedRep J x) (inducedLie J x)) →
      Set.range (fun f => (D.val (A.val f) : GeneralLinear N F → ℂ)) = inducedFunctionRange V

set_option maxHeartbeats 5000000 in
private theorem adjacentSegmentExchange_of_intervalShuffle {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F}
    (hcoc : DiscreteSeriesNormalizedCocycleFor F S) (hI : DiscreteSeriesPointIntervalShuffleFor F S) :
    DiscreteSeriesAdjacentSegmentExchangeFor F S := by
  intro a N B π hπ start len h t g C R i₀ ρ σ W ρ' σ' W' δ v T ε u α A D U V P Q A₀ D₀ E₀
    hA hD hU hV hP hQ hA₀ hD₀ hE₀ hRange
  have hsupp (j : Fin B.length) (hj : ¬ (start ≤ j.val ∧ j.val < start + (len + 1))) :
      (σ * ρ) j = j := by
    change σ (ρ j) = j
    rw [reverseInterval_supported (B := B) h (by omega) (by omega) j hj, singletonExchange_supported h j hj]
  have hmul : W * σ = σ * ρ := exchangeAdjacentIntervals_reversal start 1 len h
  have hα : α = intervalInnerPermutation B g (σ * ρ) hsupp := by
    funext i
    exact intervalInnerPermutation_product g σ ρ (σ * ρ) rfl _ _ hsupp i
  have hmul' (i : Fin C.length) : W' i * σ' i = σ' i * ρ' i := by
    change W' i * σ' i = α i
    rw [hα]
    exact intervalInnerPermutation_product g W σ (σ * ρ) hmul _ _ hsupp i
  have houtside (i : Fin C.length) (hi : i ≠ i₀) : σ' i = 1 ∧ W' i = 1 := by
    have hn : i.val ≠ start := fun he => hi (Fin.ext he)
    exact ⟨intervalInnerPermutation_one B g σ _ i hn, intervalInnerPermutation_one B g W _ i hn⟩
  have hperm : HEq (internalRefinementPermutation C R α) (σ * ρ) := by
    rw [hα]
    exact intervalInternalPermutation_heq B g (σ * ρ) hsupp
  have hW (j : Fin B.length) (hj : ¬ (start ≤ j.val ∧ j.val < start + (len + 1))) :
      W j = j := reverseInterval_supported (by omega : start + len ≤ B.length) le_rfl (by omega) j hj
  have hperm' : HEq (internalRefinementPermutation C T W') W :=
    intervalInternalPermutation_heq B g W hW
  obtain ⟨hδπ, hvt⟩ := intervalRefinement_inducingData B g π t 0
  obtain ⟨hT, hε, hu⟩ := intervalPermutedInducingData g π t 0 σ (singletonExchange_supported h)
  obtain ⟨U', hU', hUr⟩ := exists_normalizedValue_relabel (intervalRefinement_flatten B g) hδπ hvt hperm hU
  obtain ⟨V', hV', hVr⟩ := exists_normalizedValue_relabel hT hε hu hperm' hV
  have hδ (i : Fin C.length) (j : Fin (R i).length) := hπ (intervalRefinementLabel B g ⟨i, j⟩)
  have heq := hI a N C R i₀ ρ' σ' σ' W' δ hδ hmul' houtside 0 v U' V' P Q hU' hV' hP hQ
    A₀ D₀ E₀ hA₀ hD₀ hE₀ hRange
  have hcomp := normalizedValue_compAt (hcoc a N B π hπ ρ σ) t hA hD hU
  change _ = Set.range (fun f => (U.val f : GeneralLinear N F → ℂ)) at hUr
  rw [hcomp] at hUr
  exact hUr.symm.trans (heq.trans hVr)

/-- The adjacent segment exchange criterion over both archimedean fields. -/
def DiscreteSeriesAdjacentSegmentExchangeStatement : Prop :=
  DiscreteSeriesAdjacentSegmentExchangeFor ℝ realParameterSystem ∧
    DiscreteSeriesAdjacentSegmentExchangeFor ℂ complexParameterSystem

theorem discreteSeriesAdjacentSegmentExchange : DiscreteSeriesAdjacentSegmentExchangeStatement :=
  ⟨adjacentSegmentExchange_of_intervalShuffle realDiscreteSeriesNormalizedCocycle
      discreteSeriesPointIntervalShuffle.1,
    adjacentSegmentExchange_of_intervalShuffle ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesPointIntervalShuffle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
