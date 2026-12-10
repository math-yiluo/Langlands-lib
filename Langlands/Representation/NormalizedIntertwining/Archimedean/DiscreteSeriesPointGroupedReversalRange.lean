import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedPrecomposition

/-! # Reversal ranges after reindexing within groups -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private exists_normalizedValue_relabel from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange
open private permutedSource_of_product from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedPrecomposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Every regular arrow to the reversal target from a decreasing fine order
has the same range as every regular reversal from the consecutive order. -/
def DecreasingReversalRangeAt (S : ParameterSystem F) (a : Fˣ) {N : ℕ} {B : BlockShape N}
    (π : Blocks F B) (t : Fin B.length → ℂ) (w : Equiv.Perm (Fin B.length)) : Prop :=
  ∀ (u : Equiv.Perm (Fin B.length)), Antitone (fun j => (t (u j)).re) →
    let C := permutedShape B u⁻¹
    let δ := permutedBlocks (B := B) u⁻¹ π
    let s := permutedParameter (B := B) u⁻¹ t
    ∀ A D, IsNormalizedValue S a (B := C) (w * u) δ s A →
      IsNormalizedValue S a (B := B) w π t D →
      inducedFunctionRange A = inducedFunctionRange D

theorem decreasingReversalRange_relabel {a : Fˣ} {N N' : ℕ} {B : BlockShape N} {B' : BlockShape N'}
    {π : Blocks F B} {π' : Blocks F B'} {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ}
    {w : Equiv.Perm (Fin B.length)} {w' : Equiv.Perm (Fin B'.length)}
    (hN : N' = N) (hB : HEq B' B) (hπ : HEq π' π) (ht : HEq t' t) (hw : HEq w' w)
    (h : DecreasingReversalRangeAt S a π' t' w') : DecreasingReversalRangeAt S a π t w := by
  subst N'
  cases hB
  cases hπ
  cases ht
  cases hw
  exact h

private abbrev NonnegativeInversions {r : ℕ} (p : Equiv.Perm (Fin r)) (v : Fin r → ℂ) : Prop :=
  ∀ q ∈ permutationInversions r p, 0 ≤ (v q.1 - v q.2).re

private theorem nonnegativeInversions_internal {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)
    (p : ∀ i, Equiv.Perm (Fin (R i).length)) (v : ∀ i, Fin (R i).length → ℂ)
    (h : ∀ i, NonnegativeInversions (p i) (v i)) :
    NonnegativeInversions (internalRefinementPermutation B R p) (complexRefinedParameter B R v 0) := by
  let e := B.flattenBlockEquiv R
  rintro ⟨j, l⟩ hjl
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective j
  obtain ⟨⟨i', l⟩, rfl⟩ := e.surjective l
  obtain ⟨rfl, hj, hl⟩ := (mem_blockDiagonal_inversions_iff B R p i i' j l).mp hjl
  change 0 ≤ (((0 : Fin B.length → ℂ) (e.symm (e ⟨i, j⟩)).1 +
    v (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2) -
    ((0 : Fin B.length → ℂ) (e.symm (e ⟨i, l⟩)).1 +
    v (e.symm (e ⟨i, l⟩)).1 (e.symm (e ⟨i, l⟩)).2)).re
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simpa only [Pi.zero_apply, zero_add] using
    h i (j, l) ((mem_permutationInversions_iff _ _ _).mpr ⟨hj, hl⟩)

/-- The grouped comparison transfers the decreasing-source range property to
the reindexed reversal when both sets of local reversals have nonnegative
real inversion differences. -/
def DiscreteSeriesGroupedReversalRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (π : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ)
    (c w : ∀ i, Equiv.Perm (Fin (R i).length)),
    (∀ i j, ((π i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((π i) j) x) →
    (∀ i, NonnegativeInversions (w i) (v i)) →
    GroupedRangeComparison S a B R π v c w →
    let T := blockDiagonalRefinement B R c
    let ε := fun i => permutedBlocks (B := R i) (c i) (π i)
    let y := fun i => permutedParameter (B := R i) (c i) (v i)
    let z := fun i => c i * w i * (c i)⁻¹
    (∀ i, NonnegativeInversions (z i) (y i)) →
    DecreasingReversalRangeAt S a (flattenedBlocks π) (complexRefinedParameter B R v 0)
      (internalRefinementPermutation B R w) →
    DecreasingReversalRangeAt S a (flattenedBlocks (B := B) (S := T) ε)
      (complexRefinedParameter B T y 0) (internalRefinementPermutation B T z)

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 1900 in
private theorem groupedReversalRange
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hPre : DiscreteSeriesGroupedPrecompositionFor F S) : DiscreteSeriesGroupedReversalRangeFor F S := by
  intro a N B R π v c w hπ hw hGroup T ε y z hz hRange
  let Bf := B.flatten R
  let δ := flattenedBlocks π
  let θ := complexRefinedParameter B R v 0
  let W := internalRefinementPermutation B R w
  let f := internalRefinementPermutation B R c
  let Z := f * W
  obtain ⟨hShape, hBlocks, hParam⟩ := permutedRefinement_inducingData B R c π 0 v
  have hPerm : internalRefinementPermutation B T z = Z * f⁻¹ := by
    change internalRefinementPermutation B R (fun i => (c i * w i) * (c i)⁻¹) = Z * f⁻¹
    rw [internalRefinementPermutation_mul, internalRefinementPermutation_mul, internalRefinementPermutation_inv]
  refine decreasingReversalRange_relabel (B' := permutedShape Bf f)
    (π' := permutedBlocks (B := Bf) f δ) (t' := permutedParameter (B := Bf) f θ)
    (w' := Z * f⁻¹) rfl (heq_of_eq hShape) hBlocks (heq_of_eq hParam) (heq_of_eq hPerm.symm) ?_
  intro u' hu' B' δ' θ' M E' hM hE'
  let u'₀ : Equiv.Perm (Fin Bf.length) := u'
  let u := f⁻¹ * u'₀
  let B₀ := permutedShape Bf u⁻¹
  let δ₀ := permutedBlocks (B := Bf) u⁻¹ δ
  let θ₀ := permutedParameter (B := Bf) u⁻¹ θ
  have hu : Antitone (fun j => (θ (u j)).re) := hu'
  have hSrc : u'₀⁻¹ * f = u⁻¹ := by simp [u, mul_inv_rev]
  have hTarget : Z * u = (Z * f⁻¹) * u'₀ := by simp [u, mul_assoc]
  obtain ⟨hShapeM, hBlocksM, hParamM⟩ := permutedSource_of_product Bf δ θ f u'₀⁻¹ u⁻¹ hSrc
  obtain ⟨M', hM', hM'M⟩ := exists_normalizedValue_relabel
    (B := B') (B' := B₀) (π := δ') (π' := δ₀) (t := θ') (t' := θ₀)
    hShapeM.symm hBlocksM.symm hParamM.symm (heq_of_eq hTarget) hM
  obtain ⟨E, hE, hEE'⟩ := exists_normalizedValue_relabel
    (B := permutedShape Bf f) (B' := B.flatten T)
    (π := permutedBlocks (B := Bf) f δ) (π' := flattenedBlocks (B := B) (S := T) ε)
    (t := permutedParameter (B := Bf) f θ) (t' := complexRefinedParameter B T y 0)
    hShape.symm hBlocks.symm (heq_of_eq hParam.symm) (heq_of_eq hPerm) hE'
  let e := B.flattenBlockEquiv R
  obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions hH a δ
    (fun j => hπ (e.symm j).1 (e.symm j).2) W θ (nonnegativeInversions_internal B R w v hw)
  have hLocal (i : Fin B.length) :=
    exists_normalizedValue_of_nonnegativeInversions hH a (π i) (hπ i) (w i) (v i) (hw i)
  have hLocal' (i : Fin B.length) :=
    exists_normalizedValue_of_nonnegativeInversions hH a (ε i) (fun j => hπ i ((c i)⁻¹ j))
      (z i) (y i) (hz i)
  choose P hP using hLocal
  choose Q hQ using hLocal'
  obtain ⟨L, hL⟩ := exists_normalizedValue_of_nonnegativeInversions hH (B := B₀) a δ₀
    (fun j => hπ (e.symm (u j)).1 (e.symm (u j)).2) (W * u) θ₀
    (fun p hp => sub_nonneg.mpr (hu ((mem_permutationInversions_iff _ _ _).mp hp).1.le))
  have hLD := hRange u hu L D hL hD
  have hME := hPre a N B R π v c w hπ hGroup u hu D E P Q L M' hD hE hP hQ hL hM' hLD
  exact hM'M.symm.trans (hME.trans hEE')

/-- Transfer through the grouped refinement in the real and complex fields. -/
def DiscreteSeriesGroupedReversalRangeStatement : Prop :=
  DiscreteSeriesGroupedReversalRangeFor ℝ realParameterSystem ∧
  DiscreteSeriesGroupedReversalRangeFor ℂ complexParameterSystem

theorem discreteSeriesGroupedReversalRange : DiscreteSeriesGroupedReversalRangeStatement :=
  ⟨groupedReversalRange realDiscreteInversionHolomorphy discreteSeriesGroupedPrecomposition.1,
    groupedReversalRange discreteSeriesInversionHalfPlane.1 discreteSeriesGroupedPrecomposition.2⟩

end Langlands.NormalizedIntertwining.Archimedean
