import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedAdjacent
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedSorting
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReindexedPair

/-! # Local ranges and kernels for an adjacent segment exchange -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private intervalLengths from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping
open private identityPresentation_value from
  Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Comparisons of the two consecutive reversals with normalized values from a common fine source. -/
def LocalReversalComparison (S : ParameterSystem F) (a : Fˣ) {r : ℕ}
    (n k : Fin r → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin r → ℂ)
    (c u : Equiv.Perm (Fin (∑ i, (k i + 1)))) : Prop :=
  let B := segmentShape n k
  let π := segmentBlocks (n := n) k δ
  let s := segmentParameter k x
  let w := segmentReversal k
  let B₀ := permutedShape B u⁻¹
  let π₀ := permutedBlocks (B := B) u⁻¹ π
  let s₀ := permutedParameter (B := B) u⁻¹ s
  let B' := permutedShape B c
  let π' := permutedBlocks (B := B) c π
  let s' := permutedParameter (B := B) c s
  ∀ H K D E, IsNormalizedValue S a (B := B₀) (w * u) π₀ s₀ H →
    IsNormalizedValue S a (B := B₀) ((c * w) * u) π₀ s₀ K →
    IsNormalizedValue S a (B := B) w π s D →
    IsNormalizedValue S a (B := B') (c * w * c⁻¹) π' s' E →
    inducedFunctionRange H = inducedFunctionRange D ∧ inducedFunctionRange K = inducedFunctionRange E ∧
      LinearMap.ker H.val = LinearMap.ker K.val

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 1500 in
private theorem comparison_of_length_two (hPair : DiscreteSeriesReindexedPairFor F S)
    (hI : DiscreteSeriesEndpointPairIrreducibilityFor F S)
    (a : Fˣ) {r : ℕ} (hr : r = 2) (n k : Fin r → ℕ) (δ : ∀ i, Block F (n i + 1))
    (x : Fin r → ℂ) (τ : Equiv.Perm (Fin r)) (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y)
    (hx : let i := Fin.cast hr.symm 0; let j := Fin.cast hr.symm 1
      ¬ SegmentEndpointsSeparated ((x i).re - (k i : ℝ) / 2) ((x i).re + (k i : ℝ) / 2)
        ((x j).re - (k j : ℝ) / 2) ((x j).re + (k j : ℝ) / 2))
    (hu : Antitone (fun j => (segmentParameter k x (u j)).re)) :
    LocalReversalComparison S a n k δ x (segmentReindexPermutation k τ) u := by
  subst r
  exact hPair hI a n k δ x τ u hδ hx hu

set_option maxHeartbeats 1800000 in
private theorem value_eq_of_cocycle (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (a : Fˣ) {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ j, (π j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π j) x)
    {w : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    {A D : InducedMap π s (permutedBlocks (B := B) w π) (permutedParameter (B := B) w s)}
    (hA : IsNormalizedValue S a w π s A) (hD : IsNormalizedValue S a w π s D) : A = D := by
  choose x d hparam hdisc hd using fun j => (hπ j).2
  let I := identityPresentation π
  have hI : IsNormalizedValue S a 1 π s (I.value s) :=
    ⟨I, identityPresentation_isNormalized S a π hparam, one_ne_zero, rfl⟩
  have he := normalizedValue_compAt (hC a N B π hπ 1 w) s hI hD hA
  apply Subtype.ext
  rw [he, identityPresentation_value]
  exact LinearMap.comp_id _

set_option maxHeartbeats 2200000 in
private theorem comparison_of_identity_orders (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (a : Fˣ) {r : ℕ} (n k : Fin r → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin r → ℂ)
    (c u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hπ : ∀ j, (segmentBlocks (n := n) k δ j).IsIrreducibleAdmissible ∧
      ∃ y : ℝ, IsDiscreteSeriesBlock S (segmentBlocks (n := n) k δ j) y)
    (hc : c = 1) (hu : u = 1) : LocalReversalComparison S a n k δ x c u := by
  subst c u
  intro H K D E hH hK hD hE
  have hHD : H = D := value_eq_of_cocycle hC a hπ hH hD
  have hKE : K = E := value_eq_of_cocycle hC a hπ hK hE
  have hHK : H = K := value_eq_of_cocycle hC a hπ hH hK
  exact ⟨congrArg inducedFunctionRange hHD, congrArg inducedFunctionRange hKE,
    congrArg (fun A => LinearMap.ker A.val) hHK⟩

private theorem segmentParameter_antitone_of_subsingleton {r : ℕ} [Subsingleton (Fin r)]
    (k : Fin r → ℕ) (x : Fin r → ℂ) : Antitone (fun j => (segmentParameter k x j).re) := by
  intro j j' hle
  obtain ⟨⟨i, p⟩, rfl⟩ := (segmentPosition k).surjective j
  obtain ⟨⟨i', q⟩, rfl⟩ := (segmentPosition k).surjective j'
  have hi : i' = i := Subsingleton.elim _ _
  subst i'
  have hpq : p.val ≤ q.val := by
    by_contra! hqp
    exact (not_lt_of_ge hle) ((BlockShape.finSigmaFinEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hqp⟩))
  have hpq' : (p.val : ℝ) ≤ q.val := by exact_mod_cast hpq
  change (segmentParameter k x (segmentPosition k ⟨i, q⟩)).re ≤
    (segmentParameter k x (segmentPosition k ⟨i, p⟩)).re
  have hre (c : Fin (k i + 1)) : (segmentParameter k x (segmentPosition k ⟨i, c⟩)).re =
      (k i : ℝ) / 2 - c.val + (x i).re := by
    rw [segmentParameter, Equiv.symm_apply_apply, Complex.add_re, Complex.ofReal_re]
  rw [hre p, hre q]
  linarith

set_option maxHeartbeats 3300000 in
/-- Groupwise range and kernel comparisons for exchanging two adjacent segments. -/
def DiscreteSeriesGroupedLocalFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (m start : ℕ) (h : start + (1 + 1) ≤ m)
    (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin m → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y) →
    (let i : Fin m := ⟨start, by omega⟩; let j : Fin m := ⟨start + 1, by omega⟩
      ¬ SegmentEndpointsSeparated ((x i).re - (k i : ℝ) / 2) ((x i).re + (k i : ℝ) / 2)
        ((x j).re - (k j : ℝ) / 2) ((x j).re + (k j : ℝ) / 2)) →
    let C := groupedSegmentShape n k h
    let R := groupedSegmentRefinement n k h
    let g := groupedSegmentIndex n k h
    let τ := groupedAdjacentSegmentOrder h n k
    let v := groupedSegmentParameter n k h x
    ∀ i : Fin C.length, LocalReversalComparison S a (n ∘ g i) (k ∘ g i) (fun j => δ (g i j)) (x ∘ g i)
      (segmentReindexPermutation (k ∘ g i) (τ i))
      (groupedDecreasingOrder C R v i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 1500 in
private theorem groupedLocal (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hPair : DiscreteSeriesReindexedPairFor F S) : DiscreteSeriesGroupedLocalFor F S := by
  intro hI a m start h n k δ x hδ hx C R g τ v i
  let q := groupedDecreasingOrder C R v i
  let c := segmentReindexPermutation (k ∘ g i) (τ i)
  change LocalReversalComparison S a (n ∘ g i) (k ∘ g i) (fun j => δ (g i j)) (x ∘ g i) c q
  by_cases hi : i.val = start
  · let e := groupedAdjacentSegment_length h n k i hi
    have h0 : g i (Fin.cast e.symm 0) = (⟨start, by omega⟩ : Fin m) := by
      apply Fin.ext
      simpa using groupedAdjacentSegment_index_val h n k i hi (Fin.cast e.symm 0)
    have h1 : g i (Fin.cast e.symm 1) = (⟨start + 1, by omega⟩ : Fin m) := by
      apply Fin.ext
      simpa using groupedAdjacentSegment_index_val h n k i hi (Fin.cast e.symm 1)
    refine comparison_of_length_two hPair hI a e (n ∘ g i) (k ∘ g i) (fun j => δ (g i j))
      (x ∘ g i) (τ i) q (fun j => hδ (g i j)) ?_ (groupedDecreasingOrder_antitone C R v i)
    simpa only [Function.comp_apply, h0, h1] using hx
  · have hc : c = 1 := groupedAdjacentSegment_reindex_one h n k i hi
    have hlen : ((intervalRefinement (segmentBlockShape n k) h) i).length = 1 := by
      change intervalLengths start 1 i + 1 = 1
      simp [intervalLengths, hi]
    have hsub : Subsingleton (Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) := by
      rw [hlen]
      infer_instance
    have hs : Antitone fun j => (v i j).re :=
      @segmentParameter_antitone_of_subsingleton _ hsub (k ∘ g i) (x ∘ g i)
    have hq : q = 1 :=
      Tuple.sort_eq_refl_iff_monotone.mpr (fun _ _ hj => neg_le_neg (hs hj))
    have hπ (j : Fin (R i).length) := hδ (g i ((segmentPosition (k ∘ g i)).symm j).1)
    exact comparison_of_identity_orders hC a (n ∘ g i) (k ∘ g i) (fun j => δ (g i j))
      (x ∘ g i) c q hπ hc hq

/-- The local comparisons over the two archimedean fields. -/
def DiscreteSeriesGroupedLocalStatement : Prop :=
  DiscreteSeriesGroupedLocalFor ℝ realParameterSystem ∧
  DiscreteSeriesGroupedLocalFor ℂ complexParameterSystem

theorem discreteSeriesGroupedLocal : DiscreteSeriesGroupedLocalStatement :=
  ⟨groupedLocal realDiscreteSeriesNormalizedCocycle discreteSeriesReindexedPair.1,
    groupedLocal ComplexAdjacent.discreteSeriesNormalizedCocycle_complex discreteSeriesReindexedPair.2⟩

end Langlands.NormalizedIntertwining.Archimedean
