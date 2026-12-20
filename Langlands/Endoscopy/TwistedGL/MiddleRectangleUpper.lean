import Langlands.Endoscopy.TwistedGL.MiddleRectangleStatement
import Langlands.Endoscopy.TwistedGL.ReorderingNonzeroProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy

/-! # The regular path between two orders of tempered blocks -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {n : ℕ}

section Sorted

variable (B : BlockShape n) (π : Blocks.{u,max u v} F.canonicalTopologicalData B)
  (s : Fin B.length → ℂ)
  (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
  (hs : Antitone (fun i => (s i).re)) (w : Equiv.Perm (Fin B.length))

include hπ hs

set_option maxHeartbeats 1000000 in
private theorem regular_of_sorted : IsNormalizedHolomorphicAt.{u,v} F ψ ν w π s := by
  exact (temperedHolomorphy.{u,v} p F ψ ν n B π hπ w s (by
    intro ij hij
    rw [Complex.sub_re, sub_nonneg]
    exact hs ((mem_permutationInversions_iff _ _ _).mp hij).1.le)).1

set_option maxHeartbeats 2200000 in
private theorem sorted_bijective
    (hw : Antitone (fun i => (permutedParameter (B := B) w s i).re))
    (U : InducedMap F.canonicalTopologicalData B π s (permutedBlocks w π) (permutedParameter (B := B) w s))
    (hU : IsNormalizedValue.{u,v} F ψ ν w π s U) : Function.Bijective U := by
  have hinv := regular_of_sorted.{u,v} F ψ ν (permutedShape B w) (permutedBlocks w π)
      (permutedParameter (B := B) w s) (fun i => hπ (w⁻¹ i)) hw w⁻¹
  have htwice := regular_of_sorted.{u,v} F ψ ν (permutedShape (permutedShape B w) w⁻¹)
      (permutedBlocks (B := permutedShape B w) w⁻¹ (permutedBlocks w π))
      (permutedParameter (B := permutedShape B w) w⁻¹ (permutedParameter (B := B) w s))
      (fun i => hπ (w⁻¹ (w⁻¹⁻¹ i))) (by
        intro i j hij
        change (s (w⁻¹ (w⁻¹⁻¹ j))).re ≤ (s (w⁻¹ (w⁻¹⁻¹ i))).re
        have he (k : Fin B.length) : w⁻¹ (w⁻¹⁻¹ k) = k := by
          rw [inv_inv]
          exact w.symm_apply_apply k
        rw [he j, he i]
        exact hs hij) w
  exact normalizedValue_bijective_of_inverse_holomorphic.{u,v} normalizedCocycle ψ ν π
    (fun i => ⟨(hπ i).1, (hπ i).2.1⟩) w s hinv htwice U hU

set_option maxHeartbeats 1500000 in
private theorem sorted_to_sorted {D : BlockShape n} {δ : Blocks.{u,max u v} F.canonicalTopologicalData D}
    {t : Fin D.length → ℂ} (hD : permutedShape B w = D)
    (hδ : HEq (permutedBlocks w π) δ) (ht : HEq (permutedParameter (B := B) w s) t)
    (ht' : Antitone (fun i => (t i).re)) :
    (∃! U : InducedMap F.canonicalTopologicalData B π s δ t,
      IsNormalizedTo.{u,v} F ψ ν (B := B) (D := D) (π := π) (τ := δ) (s := s) (t := t) w U) ∧
    ∀ U : InducedMap F.canonicalTopologicalData B π s δ t,
      IsNormalizedTo.{u,v} F ψ ν (B := B) (D := D) (π := π) (τ := δ) (s := s) (t := t) w U →
      Function.Bijective U := by
  subst D
  have hδ' := eq_of_heq hδ
  have he := eq_of_heq ht
  subst δ t
  obtain ⟨U, hU⟩ := (regular_of_sorted.{u,v} F ψ ν B π s hπ hs w).exists_value
  have hu : ∀ V, IsNormalizedTo.{u,v} F ψ ν (B := B) (π := π) (s := s)
      (τ := permutedBlocks w π) (t := permutedParameter (B := B) w s) w V → V = U := by
    rintro V ⟨_, _, _, R, hR, rfl⟩
    rw [hR.unique hU]
    rfl
  refine ⟨⟨U, ⟨rfl, HEq.rfl, HEq.rfl, U, hU, rfl⟩, hu⟩, fun V hV => ?_⟩
  rw [hu V hV]
  exact sorted_bijective.{u,v} F ψ ν B π s hπ hs w ht' U hU

set_option maxHeartbeats 1800000 in
/-- Starting in the closed chamber, the normalized value for the composite
is regular. It agrees with the composite of any two regular values, also
when their intermediate and final targets are identified by transport. -/
private theorem sorted_comp {C D : BlockShape n}
    {ρ : Blocks.{u,max u v} F.canonicalTopologicalData C}
    {δ : Blocks.{u,max u v} F.canonicalTopologicalData D}
    {t : Fin C.length → ℂ} {z : Fin D.length → ℂ}
    (a : Equiv.Perm (Fin B.length)) (b : Equiv.Perm (Fin C.length)) (hab : HEq a b)
    (c : Equiv.Perm (Fin B.length)) (hc : a * w = c)
    (U : InducedMap F.canonicalTopologicalData B π s ρ t)
    (V : InducedMap F.canonicalTopologicalData C ρ t δ z)
    (hU : IsNormalizedTo.{u,v} F ψ ν (B := B) w U)
    (hV : IsNormalizedTo.{u,v} F ψ ν (B := C) b V) :
    letI := F.canonicalTopologicalData.topology
    IsNormalizedTo.{u,v} F ψ ν (B := B) c (V.comp U) := by
  subst c
  let := F.canonicalTopologicalData.topology
  obtain ⟨hC, hρ, ht, R, hR, rfl⟩ := hU
  subst C
  have hρ' := eq_of_heq hρ
  have ht' := eq_of_heq ht
  have hab' := eq_of_heq hab
  subst ρ t b
  obtain ⟨hD, hδ, hz, S, hS, rfl⟩ := hV
  obtain ⟨Q, hQ⟩ := (regular_of_sorted.{u,v} F ψ ν B π s hπ hs (a * w)).exists_value
  have hc := normalizedValue_comp.{u,v} normalizedCocycle (σ' := a)
    (fun i => ⟨(hπ i).1, (hπ i).2.1⟩) hR hS hQ
  refine ⟨hD, hδ, hz, Q, hQ, ?_⟩
  rw [hc]
  rfl

end Sorted

section Orders

variable (D : BlockShape n) (π : Blocks.{u,max u v} F.canonicalTopologicalData D)
  (s : Fin D.length → ℂ) (τ r r' : Equiv.Perm (Fin D.length))
  (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
  (hr : Antitone (fun i => (s (r i)).re))
  (hr' : Antitone (fun i => (s (τ⁻¹ (r' i))).re))

include hr in
private theorem sorted_read :
    Antitone (fun i => (permutedParameter (B := D) r⁻¹ s i).re) := by
  intro i j hij
  change (s (r⁻¹⁻¹ j)).re ≤ (s (r⁻¹⁻¹ i)).re
  rw [inv_inv]
  exact hr hij

include hπ hr hr' in
set_option maxHeartbeats 1600000 in
/-- The two global orders of the same blocks determine a unique normalized
intertwiner between them, and that intertwiner is bijective. -/
theorem acrossOrders_bijective :
    (∃! U, IsAcrossOrders.{u,v} F ψ ν D π s τ r r' U) ∧
    ∀ U, IsAcrossOrders.{u,v} F ψ ν D π s τ r r' U → Function.Bijective U := by
  let B := permutedShape D r⁻¹
  let C := permutedShape D τ
  let w := r'⁻¹ * τ * r
  have hD : permutedShape B w = permutedShape C r'⁻¹ := by
    refine BlockShape.ext_of_size rfl fun i => ?_
    change D.size (r⁻¹⁻¹ (r⁻¹ (τ⁻¹ (r'⁻¹⁻¹ i)))) = D.size (τ⁻¹ (r'⁻¹⁻¹ i))
    rw [inv_inv r]
    exact congrArg D.size (r.apply_symm_apply _)
  refine sorted_to_sorted.{u,v} F ψ ν B (permutedBlocks r⁻¹ π)
    (permutedParameter (B := D) r⁻¹ s) (fun i => hπ (r⁻¹⁻¹ i))
    (sorted_read D s r hr) w hD ?_ ?_ ?_
  · apply blocks_heq_of_cast F.canonicalTopologicalData hD
    intro i
    change HEq (π (r⁻¹⁻¹ (r⁻¹ (τ⁻¹ (r'⁻¹⁻¹ i))))) (π (τ⁻¹ (r'⁻¹⁻¹ i)))
    have aux (x y : Fin D.length) (h : x = y) : HEq (π x) (π y) := by subst y; rfl
    exact aux _ _ (show r⁻¹⁻¹ (r⁻¹ (τ⁻¹ (r'⁻¹⁻¹ i))) = τ⁻¹ (r'⁻¹⁻¹ i) by
      rw [inv_inv r]
      exact r.apply_symm_apply _)
  · apply params_heq_of_cast hD
    intro i
    change s (r⁻¹⁻¹ (r⁻¹ (τ⁻¹ (r'⁻¹⁻¹ i)))) = s (τ⁻¹ (r'⁻¹⁻¹ i))
    rw [inv_inv r]
    exact congrArg s (r.apply_symm_apply _)
  · exact sorted_read C (permutedParameter (B := D) τ s) r' hr'

set_option maxHeartbeats 1200000 in
/-- A normalized reordering uses the target transport for cancelling the sort. -/
theorem IsReorderingValue.normalizedTo {A : ReorderingMap F D π s r}
    (hA : IsReorderingValue.{u,v} F D π s r ψ ν A) :
    IsNormalizedTo.{u,v} F ψ ν (B := permutedShape D r⁻¹) (D := D)
      (π := permutedBlocks r⁻¹ π) (s := permutedParameter (B := D) r⁻¹ s) (τ := π) (t := s) r A := by
  obtain ⟨R, hR, rfl⟩ := hA
  exact ⟨permutedShape_undoSort D r, permutedBlocks_undoSort_heq F.canonicalTopologicalData D r π,
    heq_of_eq (permutedParameter_undoSort D r s), R, hR, rfl⟩

include hπ hr in
set_option maxHeartbeats 2500000 in
/-- Going across the global orders and then down to the permuted rows gives
the normalized value for the single permutation `τ * r`. -/
theorem acrossOrders_comp_reordering
    (U : InducedMap F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ s)
      (permutedBlocks (B := permutedShape D τ) r'⁻¹ (permutedBlocks τ π))
      (permutedParameter (B := permutedShape D τ) r'⁻¹ (permutedParameter τ s)))
    (A' : ReorderingMap F (permutedShape D τ) (permutedBlocks τ π) (permutedParameter τ s) r')
    (hU : IsAcrossOrders.{u,v} F ψ ν D π s τ r r' U)
    (hA' : IsReorderingValue.{u,v} F (permutedShape D τ) (permutedBlocks τ π)
      (permutedParameter τ s) r' ψ ν A') :
    letI := F.canonicalTopologicalData.topology
    IsNormalizedTo.{u,v} F ψ ν (B := permutedShape D r⁻¹) (D := permutedShape D τ)
      (π := permutedBlocks r⁻¹ π) (s := permutedParameter (B := D) r⁻¹ s)
      (τ := permutedBlocks τ π) (t := permutedParameter (B := D) τ s) (τ * r) (A'.comp U) := by
  let C := permutedShape D τ
  have hV := IsReorderingValue.normalizedTo.{u,v} F ψ ν C (permutedBlocks τ π)
    (permutedParameter (B := D) τ s) r' hA'
  have hmul : r' * (r'⁻¹ * τ * r) = τ * r := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  exact sorted_comp.{u,v} F ψ ν (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
    (permutedParameter (B := D) r⁻¹ s) (fun i => hπ (r⁻¹⁻¹ i)) (sorted_read D s r hr)
    (r'⁻¹ * τ * r) (C := permutedShape C r'⁻¹) (D := C)
    (ρ := permutedBlocks (B := C) r'⁻¹ (permutedBlocks τ π)) (δ := permutedBlocks τ π)
    (t := permutedParameter (B := C) r'⁻¹ (permutedParameter (B := D) τ s))
    (z := permutedParameter (B := D) τ s) r' r' HEq.rfl (τ * r) hmul U A' hU hV

end Orders

end Langlands.Endoscopy.TwistedGL
