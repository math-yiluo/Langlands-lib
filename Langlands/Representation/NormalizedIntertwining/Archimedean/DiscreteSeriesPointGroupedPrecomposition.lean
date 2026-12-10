import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRangeTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange

/-! # Precomposition through the groupwise decreasing fine source -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private InternalNormalizedMap from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalKernel
open private InternalValue LocalValues from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedRange
open private exists_normalizedValue_relabel from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private abbrev NormalizedMap {N : ℕ} {B : BlockShape N} (π : Blocks F B)
    (t : Fin B.length → ℂ) (w : Equiv.Perm (Fin B.length)) :=
  InducedMap π t (permutedBlocks w π) (permutedParameter w t)

set_option maxHeartbeats 2600000 in
private theorem pairedValues_relabel {a : Fˣ} {N : ℕ} {B B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ}
    {w z : Equiv.Perm (Fin B.length)} {w' z' : Equiv.Perm (Fin B'.length)}
    (hB : B' = B) (hπ : HEq π' π) (ht : HEq t' t) (hw : HEq w' w) (hz : HEq z' z)
    {A : NormalizedMap π t w} {D : NormalizedMap π t z}
    (hA : IsNormalizedValue S a w π t A) (hD : IsNormalizedValue S a z π t D)
    (hker : LinearMap.ker A.val = LinearMap.ker D.val) :
    ∃ (A' : NormalizedMap π' t' w') (D' : NormalizedMap π' t' z'),
      IsNormalizedValue S a w' π' t' A' ∧ IsNormalizedValue S a z' π' t' D' ∧
      inducedFunctionRange A' = inducedFunctionRange A ∧ inducedFunctionRange D' = inducedFunctionRange D ∧
      LinearMap.ker A'.val = LinearMap.ker D'.val := by
  subst B'
  cases hπ
  cases ht
  cases hw
  cases hz
  exact ⟨A, D, hA, hD, rfl, rfl, hker⟩

omit [MeasurableSpace F] in
set_option maxHeartbeats 1800000 in
private theorem permutedSource_of_product {N : ℕ} (B : BlockShape N) (π : Blocks F B)
    (t : Fin B.length → ℂ) (x y b : Equiv.Perm (Fin B.length)) (h : y * x = b) :
    let C := permutedShape B x
    permutedShape C y = permutedShape B b ∧
    HEq (permutedBlocks (B := C) y (permutedBlocks x π)) (permutedBlocks b π) ∧
    HEq (permutedParameter (B := C) y (permutedParameter x t)) (permutedParameter b t) := by
  subst b
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private theorem internalPermutation_from_sorted {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)
    (q w : ∀ i, Equiv.Perm (Fin (R i).length)) :
    let T := blockDiagonalRefinement B R (fun i => (q i)⁻¹)
    let b := internalRefinementPermutation B R (fun i => (q i)⁻¹)
    internalRefinementPermutation B T (fun i => w i * q i) =
      internalRefinementPermutation B R w * b⁻¹ := by
  intro T b
  change internalRefinementPermutation B R (fun i => w i * q i) =
    internalRefinementPermutation B R w * b⁻¹
  rw [internalRefinementPermutation_mul, show b = internalRefinementPermutation B R (fun i => (q i)⁻¹) from rfl,
    internalRefinementPermutation_inv]
  simp

set_option maxHeartbeats 5600000 in
/-- Equality with the consecutive reversal range transfers through the
common pre-shuffle when the two grouped values have equal kernels. -/
def DiscreteSeriesGroupedPrecompositionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (π : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ)
    (c w : ∀ i, Equiv.Perm (Fin (R i).length)),
    (∀ i j, ((π i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((π i) j) x) →
    GroupedRangeComparison S a B R π v c w →
    let C := blockDiagonalRefinement B R c
    let γ := fun i => permutedBlocks (B := R i) (c i) (π i)
    let y := fun i => permutedParameter (B := R i) (c i) (v i)
    let e := fun i => c i * w i * (c i)⁻¹
    let Bf := B.flatten R
    let δ := flattenedBlocks π
    let θ := complexRefinedParameter B R v 0
    let W := internalRefinementPermutation B R w
    let Z := internalRefinementPermutation B R c * W
    ∀ (u : Equiv.Perm (Fin Bf.length)), Antitone (fun j => (θ (u j)).re) →
    let B₀ := permutedShape Bf u⁻¹
    let δ₀ := permutedBlocks (B := Bf) u⁻¹ δ
    let θ₀ := permutedParameter (B := Bf) u⁻¹ θ
    ∀ (D : InternalNormalizedMap (R := R) w π 0 v)
      (E : InternalNormalizedMap (R := C) e γ 0 y)
      (P : ∀ i, InternalRefinementMap (R := R) w π v i)
      (Q : ∀ i, InternalRefinementMap (R := C) e γ y i)
      (L : NormalizedMap (B := B₀) δ₀ θ₀ (W * u))
      (M : NormalizedMap (B := B₀) δ₀ θ₀ (Z * u)),
      InternalValue (R := R) S a w π 0 v D →
      InternalValue (R := C) S a e γ 0 y E →
      LocalValues (R := R) S a w π v P →
      LocalValues (R := C) S a e γ y Q →
      IsNormalizedValue S a (B := B₀) (W * u) δ₀ θ₀ L →
      IsNormalizedValue S a (B := B₀) (Z * u) δ₀ θ₀ M →
      inducedFunctionRange L = inducedFunctionRange D →
      inducedFunctionRange M = inducedFunctionRange E

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 1600 in
private theorem groupedPrecomposition (hSort : DiscreteSeriesGroupedSortingFor F S)
    (hTransfer : DiscreteSeriesRangeTransferFor F S) : DiscreteSeriesGroupedPrecompositionFor F S := by
  intro a N B R π v c w hπ hGroup C γ y e Bf δ θ W Z u hu B₀ δ₀ θ₀ D E P Q L M
    hD hE hP hQ hL hM hLD
  let q := groupedDecreasingOrder B R v
  let T := blockDiagonalRefinement B R (fun i => (q i)⁻¹)
  let b := internalRefinementPermutation B R (fun i => (q i)⁻¹)
  let p := b * u
  let W' := W * b⁻¹
  let Z' := Z * b⁻¹
  have hp : p * u⁻¹ = b := by simp [p, mul_assoc]
  have hLperm : W' * p = W * u := by simp [W', p, mul_assoc]
  have hMperm : Z' * p = Z * u := by simp [Z', p, mul_assoc]
  obtain ⟨H, K, hH, hK, hHD, hKE, hHK⟩ := hGroup D E P Q hD hE hP hQ
  obtain ⟨_, _, hPre⟩ := hSort a N B R π hπ 0 v
  obtain ⟨U, hU⟩ := hPre u hu
  obtain ⟨hShape, hBlocks, hParam⟩ := permutedRefinement_inducingData B R (fun i => (q i)⁻¹) π 0 v
  obtain ⟨hShape', hBlocks', hParam'⟩ := permutedSource_of_product Bf δ θ u⁻¹ p b hp
  have hW : W' = internalRefinementPermutation B T (fun i => w i * q i) :=
    (internalPermutation_from_sorted B R q w).symm
  have hZ : Z' = internalRefinementPermutation B T (fun i => (c i * w i) * q i) := by
    rw [internalPermutation_from_sorted B R q (fun i => c i * w i), internalRefinementPermutation_mul]
  obtain ⟨H', K', hH', hK', hH'H, hK'K, hHK'⟩ := pairedValues_relabel
    (hShape'.trans hShape) (hBlocks'.trans hBlocks) (hParam'.trans (heq_of_eq hParam))
    (heq_of_eq hW) (heq_of_eq hZ) hH hK hHK
  obtain ⟨L', hL', hL'L⟩ := exists_normalizedValue_relabel (B := B₀) (B' := B₀)
    (π := δ₀) (π' := δ₀) (t := θ₀) (t' := θ₀) (w := W * u) (w' := W' * p)
    rfl HEq.rfl HEq.rfl (heq_of_eq hLperm) hL
  obtain ⟨M', hM', hM'M⟩ := exists_normalizedValue_relabel (B := B₀) (B' := B₀)
    (π := δ₀) (π' := δ₀) (t := θ₀) (t' := θ₀) (w := Z * u) (w' := Z' * p)
    rfl HEq.rfl HEq.rfl (heq_of_eq hMperm) hM
  have hδ₀ (j : Fin B₀.length) :=
    hπ ((B.flattenBlockEquiv R).symm (u j)).1 ((B.flattenBlockEquiv R).symm (u j)).2
  have hL'H' : inducedFunctionRange L' = inducedFunctionRange H' :=
    hL'L.trans (hLD.trans (hHD.symm.trans hH'H.symm))
  have hM'K' := hTransfer a N B₀ δ₀ θ₀ hδ₀ p W' Z' U H' K' L' M'
    hU hH' hK' hL' hM' hHK'.le hL'H'
  exact hM'M.symm.trans (hM'K'.trans (hK'K.trans hKE))

/-- The transfer from a decreasing fine source over the real and complex fields. -/
def DiscreteSeriesGroupedPrecompositionStatement : Prop :=
  DiscreteSeriesGroupedPrecompositionFor ℝ realParameterSystem ∧
  DiscreteSeriesGroupedPrecompositionFor ℂ complexParameterSystem

theorem discreteSeriesGroupedPrecomposition : DiscreteSeriesGroupedPrecompositionStatement :=
  ⟨groupedPrecomposition discreteSeriesGroupedSorting.1 discreteSeriesRangeTransfer.1,
    groupedPrecomposition discreteSeriesGroupedSorting.2 discreteSeriesRangeTransfer.2⟩

end Langlands.NormalizedIntertwining.Archimedean
