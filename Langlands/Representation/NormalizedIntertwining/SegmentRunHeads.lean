import Langlands.Representation.NormalizedIntertwining.SegmentRunSpeh
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage
import Langlands.Representation.NormalizedIntertwining.SubblockPairPolynomials
import Langlands.Representation.Classification.SpehSegmentParameters
import Langlands.Correspondence.AssemblySquareIntegrablePreimageReduction

/-!
# Multisegment parameters of the item images

The image of the reversal of an item at its source offsets is the Langlands quotient of the
centred Speh induction of its member, so its multisegment is the sum of the twists of the
member's segment by the source offsets (`itemImage_isLanglandsHead`). Hence the pair
denominators of the item images factor through those of the members
(`arr_hasRefinedPairPolynomials`).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis PadicField.TopologicalData

universe uF uV

theorem sum_singleton_ofFn {α : Type*} {r : ℕ} (f : Fin r → α) :
    ∑ k, ({f k} : Multiset α) = (List.ofFn f : Multiset α) := by
  rw [← Fin.univ_val_map, Finset.sum_eq_multiset_sum]
  calc (Finset.univ.val.map fun k => ({f k} : Multiset α)).sum
      = ((Finset.univ.val.map f).map fun a => ({a} : Multiset α)).sum := by
        rw [Multiset.map_map]
        rfl
    _ = Finset.univ.val.map f := Multiset.sum_map_singleton _

section Heads

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))

local notation "𝕋" => F.canonicalTopologicalData

/-- The twists of a segment by the source offsets of an item form the centred Speh
multisegment of the item's length. -/
theorem sum_twist_itemSourceOffsets (Δ : (𝕋).Segment.{max uF uV, uF}) (x : Fin m × ℕ × ℕ)
    (hx : x.2.1 ≤ x.2.2) :
    ∑ r, Multisegment.twist (itemSourceOffsets n x r) ({Δ} : (𝕋).Multisegment.{max uF uV, uF}) =
      Classification.spehSegmentMultisegment Δ (itemLen x) := by
  unfold Classification.spehSegmentMultisegment
  rw [← sum_singleton_ofFn]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold Multisegment.twist
  rw [Multiset.map_singleton]
  congr 2
  have h1 : ((x.2.2 - x.2.1 : ℕ) : ℝ) = (x.2.2 : ℝ) - x.2.1 := by rw [Nat.cast_sub hx]
  have h2 : ((itemLen x : ℕ) : ℝ) = (x.2.2 : ℝ) + 1 - x.2.1 := by
    unfold itemLen
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [itemSourceOffsets]
  rw [h1, h2]
  ring

theorem itemLen_pos_of_le {x : Fin m × ℕ × ℕ} (hx : x.2.1 ≤ x.2.2) : 0 < itemLen x := by
  unfold itemLen
  omega

set_option maxHeartbeats 1000000 in
/-- The image of the reversal of an item at its source offsets is the Langlands quotient of
the sum of the twists of the member's segment by the source offsets. -/
theorem itemImage_isLanglandsHead (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (Δ : Fin m → (𝕋).Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = n i + 1)
    (hhead : ∀ i, (𝕋).IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i))
    (x : Fin m × ℕ × ℕ) (hx : x.2.1 ≤ x.2.2) :
    (∑ r, Multisegment.twist (itemSourceOffsets n x r)
        ({Δ x.1} : (𝕋).Multisegment.{max uF uV, uF})).IsLanglandsHead
      (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm (itemSourceOffsets n x)
        (Qi x)) := by
  let := (𝕋).topology
  let d : Classification.SpehDatum.{uF, uV} F 𝕋 :=
    ⟨n x.1 + 1, Nat.succ_pos _, itemLen x, itemLen_pos_of_le hx, π x.1⟩
  have hanti : Antitone (fun j : Fin (itemShape n x).length =>
      ((itemSourceOffsets n x j : ℂ)).re) := by
    intro i j hij
    simp only [Complex.ofReal_re, itemSourceOffsets]
    have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij
    linarith
  obtain ⟨-, hh⟩ := hL p F ψ ν _ (itemShape n x) (itemBlocks 𝕋 n π x) (fun _ => hπ x.1) _ hanti
  have h := hh _ ⟨Qi x, hQi x, hQv x, rfl⟩
  obtain ⟨e⟩ := nonempty_range_equiv_blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x)
    Fin.revPerm (itemSourceOffsets n x) (Qi x)
  have h₂ := (h.of_targetEquiv e).of_equiv
    (yEquiv 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) (itemSourceOffsets n x)).symm
  have he : itemSourceOffsets n x = d.exponent := by
    funext r
    have h1 : ((x.2.2 - x.2.1 : ℕ) : ℝ) = (x.2.2 : ℝ) - x.2.1 := by rw [Nat.cast_sub hx]
    have h2 : ((itemLen x : ℕ) : ℝ) = (x.2.2 : ℝ) + 1 - x.2.1 := by
      unfold itemLen
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    change ((x.2.2 - x.2.1 : ℕ) : ℝ) / 2 - (r : ℕ) = ((itemLen x : ℝ) - 1) / 2 - (r : ℕ)
    rw [h1, h2]
    ring
  have hhd : Classification.IsIrreducibleHead
      (d.segmentProductDatum (Δ x.1) (hΔ x.1)).induced.representation
      (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm (itemSourceOffsets n x)
        (Qi x)).representation := by
    rw [d.segmentProductDatum_induced]
    unfold Classification.SpehDatum.centeredInduced
    rw [← he]
    exact h₂
  refine ⟨d.segmentProductDatum (Δ x.1) (hΔ x.1), ?_,
    d.segmentProductDatum_isPrecedenceOrdered (Δ x.1) (hΔ x.1),
    d.segmentProductDatum_hasSegmentHeads (Δ x.1) (hΔ x.1) (hhead x.1), hhd⟩
  rw [d.segmentProductDatum_multisegment]
  exact (sum_twist_itemSourceOffsets n (Δ x.1) x hx).symm

set_option maxHeartbeats 1000000 in
/-- The pair denominators of the item images of an arrangement factor through those of their
members. -/
theorem arr_hasRefinedPairPolynomials (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (Δ : Fin m → (𝕋).Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = n i + 1)
    (hhead : ∀ i, (𝕋).IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i))
    (k : Fin m → ℕ) {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) :
    HasRefinedPairPolynomials.{uF, uV} F ψ ν (arrShape n hA)
      (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
      (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))
      (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks 𝕋 n k π hA g))
      (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA)) := by
  refine hasRefinedPairPolynomials_of_exists_isLanglandsHead F ψ ν fun g =>
    ⟨fun _ => {Δ (A[g]).1}, fun r => ?_, ?_⟩
  · exact Multisegment.isLanglandsHead_singleton_of_degree_eq (Δ _) (hΔ _) (π _) (hhead _)
  · have h := itemImage_isLanglandsHead ψ ν n π Qi hL hπ hQi hQv Δ hΔ hhead A[g] (hA.valid g).1
    have hs : ∑ r : Fin (itemShape n A[g]).length, Multisegment.twist
          (itemSourceOffsets n A[g] ((Fin.revPerm : Equiv.Perm (Fin (itemShape n A[g]).length))⁻¹ r))
          ({Δ (A[g]).1} : (𝕋).Multisegment.{max uF uV, uF}) =
        ∑ r, Multisegment.twist (itemSourceOffsets n A[g] r)
          ({Δ (A[g]).1} : (𝕋).Multisegment.{max uF uV, uF}) :=
      Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (itemShape n A[g]).length))⁻¹
        (fun r => Multisegment.twist (itemSourceOffsets n A[g] r)
          ({Δ (A[g]).1} : (𝕋).Multisegment.{max uF uV, uF}))
    exact hs ▸ h

end Heads

end Langlands.NormalizedIntertwining
