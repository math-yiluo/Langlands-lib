import Langlands.Endoscopy.UntwistedGL.CoTemperedRowsStatement
import Langlands.Endoscopy.TwistedGL.LanglandsProjectionProof
import Langlands.Endoscopy.TwistedGL.LeftRectangleProof
import Langlands.Endoscopy.TwistedGL.MatchedRowsProof
import Langlands.Endoscopy.TwistedGL.MiddleRectangleProof
import Langlands.Endoscopy.TwistedGL.RightRectangleProof
import Langlands.Endoscopy.TwistedGL.TemperedFromJacquetProof

/-! # Descent of the untwisted identity to the row images -/

noncomputable section

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining TwistedGL
  GenericIntertwining.BlockModels

universe u v

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] fieldTopology

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {n : ℕ} {B D : BlockShape n}

local notation "𝕋" => F.canonicalTopologicalData

private theorem stable_parameters {m : ℕ} (τ r : Equiv.Perm (Fin m))
    (s : Fin m → ℂ) (hs : ∀ i, s (τ⁻¹ i) = s i) (hi : ∀ i, (s i).im = 0)
    (hr : Antitone (fun i => (s (r i)).re)) :
    let w := r⁻¹ * τ * r
    (∀ i, s (r (w⁻¹ i)) = s (r i)) ∧
    ∀ ij ∈ permutationInversions m w, s (r ij.1) = s (r ij.2) := by
  intro w
  have h (i : Fin m) : s (r (w⁻¹ i)) = s (r i) := by
    have hr' : ∀ j, r (r⁻¹ j) = j := r.apply_symm_apply
    simp only [w, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hr', hs]
  have h' (i : Fin m) : s (r (w i)) = s (r i) := by
    simpa using (h (w i)).symm
  refine ⟨h, ?_⟩
  intro ij hij
  obtain ⟨hlt, hgt⟩ := (mem_permutationInversions_iff m w ij).mp hij
  apply Complex.ext
  · have he := hr hgt.le
    simp only [h'] at he
    exact le_antisymm he (hr hlt.le)
  · rw [hi, hi]

private theorem sorted_identity (hid : EqualExponentStatement.{u,v}) (hn : 0 < n)
    {π' π : Blocks.{u,max u v} 𝕋 D} {s : Fin D.length → ℂ}
    (τ r : Equiv.Perm (Fin D.length)) (e : BlockEquivalences 𝕋 D π' π)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (𝕋).IsTempered (π i).representation)
    (hs : permutedParameter (B := D) τ s = s) (hi : ∀ i, (s i).im = 0)
    (hr : Antitone (fun i => (s (r i)).re))
    (hl : LeviNormalized.{u,v} F ψ (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
      (r⁻¹ * τ * r) (reorderedEquivalences 𝕋 D π' π e r)) :
    BlockIdentity.{u,v} F ψ ν (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
      (r⁻¹ * τ * r) (reorderedEquivalences 𝕋 D π' π e r) (permutedParameter r⁻¹ s) := by
  have ht := stable_parameters τ r s (congrFun hs) hi hr
  refine hid F ψ ν hn (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
    (r⁻¹ * τ * r) (reorderedEquivalences 𝕋 D π' π e r)
    (permutedParameter (B := D) r⁻¹ s) (fun i => hπ (r⁻¹⁻¹ i)) ?_ ?_ ?_ hl
  · intro i
    obtain ⟨h, hδ, -⟩ := hl
    let w := r⁻¹ * τ * r
    refine (blockRankIso_of_index_eq (permutedBlocks r⁻¹ π)
      (w.symm_apply_apply i).symm).trans ?_
    refine (blockRankIso_of_heq h hδ (w i) (w i) rfl).trans ?_
    exact Classification.RankIso.of_iso (SmoothRep.mkIso
      (reorderedEquivalences 𝕋 D π' π e r (w i)))
  · funext i
    simp only [permutedParameter, inv_inv]
    exact ht.1 i
  · simp only [permutedParameter, inv_inv]
    exact ht.2

section Transport

variable {S : BlockRefinement B} {δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)}
  {v₀ : ∀ i, Fin (S i).length → ℝ}
  {Q' : RowFamilies F B S δ' (rowReversals B S)}
  {Q : RowFamilies F B S δ (rowReversals B S)}

private theorem rows_congr {R : BlockRefinement D}
    {κ : ∀ i, Blocks.{u,max u v} 𝕋 (R i)} {u₀ : ∀ i, Fin (R i).length → ℝ}
    {P : RowFamilies F D R κ (rowReversals D R)}
    (L : Blocks.{u,max u v} 𝕋 B) (l : RowMaps F B S δ v₀ L)
    (hB : B = D) (hS : HEq S R) (hv : HEq v₀ u₀) (hδ : HEq δ κ) (hQ : HEq Q P)
    (hL : L = (rowImages.{u,v} F B S δ v₀ Q)) (hl : HEq l (imageRowMaps.{u,v} F B S δ v₀ Q)) :
    (TemperedRows F B S δ → TemperedRows F D R κ) ∧
    (RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q →
      RegularRows F D R κ (rowReversals D R) u₀ ψ ν P) ∧
    B.flatten S = D.flatten R ∧
    HEq (firstBlocks F B S δ) (firstBlocks F D R κ) ∧
    HEq (firstParameter B S v₀) (firstParameter D R u₀) ∧
    HEq L (rowImages.{u,v} F D R κ u₀ P) ∧
    HEq (fromRows.{u,v} F B S δ v₀ L l 0)
      (fromRows.{u,v} F D R κ u₀ (rowImages.{u,v} F D R κ u₀ P)
        (imageRowMaps.{u,v} F D R κ u₀ P) 0) := by
  cases hB
  cases hS
  cases hv
  cases hδ
  cases hQ
  subst L
  cases hl
  exact ⟨id, id, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem permuted_images (σ : Equiv.Perm (Fin B.length)) :
    permutedBlocks σ (rowImages.{u,v} F B S δ v₀ Q) =
      rowImages.{u,v} F (permutedShape B σ) (permutedRefinement B S σ)
      (fun i => δ (σ⁻¹ i)) (fun i => v₀ (σ⁻¹ i)) (fun i => Q (σ⁻¹ i)) := by
  funext i
  rfl

private theorem permuted_quotients (σ : Equiv.Perm (Fin B.length)) :
    HEq (fun i : Fin B.length => (imageRowMaps.{u,v} F B S δ v₀ Q) (σ⁻¹ i))
      (imageRowMaps.{u,v} F (permutedShape B σ) (permutedRefinement B S σ)
        (fun i => δ (σ⁻¹ i)) (fun i => v₀ (σ⁻¹ i)) (fun i => Q (σ⁻¹ i))) := by
  apply heq_of_eq
  funext i
  rfl

set_option maxHeartbeats 600000 in
private theorem quotient_is_fromRows :
    HEq (fromRows.{u,v} F B S δ v₀ (rowImages.{u,v} F B S δ v₀ Q) (imageRowMaps.{u,v} F B S δ v₀ Q) 0)
      (rowQuotient.{u,v} F B S δ (rowReversals B S) v₀ Q 0) := by
  unfold fromRows rowQuotient
  rfl

set_option maxHeartbeats 900000 in
private theorem permuted_columns {σ : Equiv.Perm (Fin B.length)}
    (hp : PermutedRows.{u,v} F B S δ' δ v₀ Q' Q σ)
    (ht : TemperedRows F B S δ)
    (hQ : RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q) :
    let τ := refinedPermutation B S σ
    TemperedRows F B S δ' ∧ RegularRows F B S δ' (rowReversals B S) v₀ ψ ν Q' ∧
    permutedShape (B.flatten S) τ = B.flatten S ∧
    HEq (permutedBlocks τ (firstBlocks F B S δ)) (firstBlocks F B S δ') ∧
    permutedParameter (B := B.flatten S) τ (firstParameter B S v₀) = firstParameter B S v₀ ∧
    HEq (permutedBlocks σ (rowImages.{u,v} F B S δ v₀ Q)) (rowImages.{u,v} F B S δ' v₀ Q') ∧
    HEq (fromPermutedRows.{u,v} F B S δ v₀ (rowImages.{u,v} F B S δ v₀ Q)
      (imageRowMaps.{u,v} F B S δ v₀ Q) σ 0)
      (rowQuotient.{u,v} F B S δ' (rowReversals B S) v₀ Q' 0) := by
  obtain ⟨hb, hS, hv, hδ, hp⟩ := hp
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := rows_congr.{u,v} (ν := ν)
    (B := permutedShape B σ) (S := permutedRefinement B S σ) (D := B) (R := S)
    (v₀ := fun i => v₀ (σ⁻¹ i)) (δ := fun i => δ (σ⁻¹ i)) (Q := fun i => Q (σ⁻¹ i))
    (κ := δ') (u₀ := v₀) (P := Q') (permutedBlocks σ (rowImages.{u,v} F B S δ v₀ Q))
    (fun i => imageRowMaps.{u,v} F B S δ v₀ Q (σ⁻¹ i)) hb hS hv hδ hp
    (permuted_images.{u,v} (δ := δ) (v₀ := v₀) (Q := Q) σ)
    (permuted_quotients.{u,v} (δ := δ) (v₀ := v₀) (Q := Q) σ)
  refine ⟨h₁ (fun i => ht (σ⁻¹ i)), h₂ (fun i => hQ (σ⁻¹ i)),
    (permutedShape_flatten B S σ).symm.trans h₃, ?_, ?_, h₆, ?_⟩
  · exact (permutedFlatten_family_heq B S σ 𝕋 δ).symm.trans h₄
  · exact eq_of_heq ((permutedFlatten_parameter_heq B S σ v₀ 0).symm.trans h₅)
  · exact (fromPermutedRows_heq.{u,v} F B S δ v₀ (rowImages.{u,v} F B S δ v₀ Q)
      (imageRowMaps.{u,v} F B S δ v₀ Q) σ).trans (h₇.trans
      (quotient_is_fromRows.{u,v} (δ := δ') (v₀ := v₀) (Q := Q')))

end Transport

/-- Change the target column by equality of its data. After this identification
the right rectangle and the identity on the sorted induction give the identity
on every vector in the image of the projection. -/
private theorem descend {C E : BlockShape n}
    {π' π : Blocks.{u,max u v} 𝕋 D} {J' J : Blocks.{u,max u v} 𝕋 B}
    {κ : Blocks.{u,max u v} 𝕋 E} {L : Blocks.{u,max u v} 𝕋 C}
    {s : Fin D.length → ℂ} {t : Fin E.length → ℂ}
    {σ : Equiv.Perm (Fin B.length)} {r w : Equiv.Perm (Fin D.length)}
    {r' : Equiv.Perm (Fin E.length)}
    {A : ReorderingMap.{u,v} F D π s r} {A' : ReorderingMap.{u,v} F E κ t r'}
    {d : InducedMap 𝕋 D π s J 0} {d' : InducedMap 𝕋 D π' s J' 0}
    {d₁ : InducedMap 𝕋 E κ t L 0}
    {U : InducedMap 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ s) (permutedBlocks r'⁻¹ κ) (permutedParameter r'⁻¹ t)}
    {R : InducedMap 𝕋 B J 0 L 0}
    (e : BlockEquivalences 𝕋 D π' π) (b : BlockEquivalences 𝕋 B J' J)
    (hE : E = D) (hκ : HEq κ π') (ht : HEq t s) (hr : HEq r' r)
    (hC : C = B) (hL : HEq L J') (hd₁ : HEq d₁ d')
    (hA' : IsReorderingValue.{u,v} F E κ t r' ψ ν A')
    (hU : IsNormalizedTo.{u,v} F ψ ν (B := permutedShape D r⁻¹) w U)
    (hR : IsNormalizedTo.{u,v} F ψ ν σ R)
    (hm : ∀ f, d₁ (A' (U f)) = R (d (A f)))
    (hp : Function.Surjective (d.comp A))
    (hh : ∀ X, IsReorderingValue.{u,v} F D π' s r ψ ν X →
      RightRectangle.{u,v} F B D J' J π' π s r X A d' d e b)
    (hid : BlockIdentity.{u,v} F ψ ν (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π) w
      (reorderedEquivalences 𝕋 D π' π e r) (permutedParameter r⁻¹ s)) :
    BlockIdentity.{u,v} F ψ ν B J' J σ b 0 := by
  subst E C
  have hk := eq_of_heq hκ
  have hts := eq_of_heq ht
  have hr' := eq_of_heq hr
  have hL' := eq_of_heq hL
  subst κ t r' L
  have hd := eq_of_heq hd₁
  subst d₁
  refine ⟨⟨R, hR, fun _ hv => IsNormalizedTo.unique hv hR⟩, fun V hv => ?_⟩
  rw [IsNormalizedTo.unique hv hR]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  obtain ⟨f, rfl⟩ := hp y
  change induceBlocks 𝕋 B J' J b 0 (R (d (A f))) = d (A f)
  have htop := DFunLike.congr_fun (hid.2 U hU) f
  change induceBlocks 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
    (reorderedEquivalences 𝕋 D π' π e r)
    (permutedParameter (B := D) r⁻¹ s) (U f) = f at htop
  have hrct := (hh A' hA').2.2.2.2.2 (U f)
  rw [htop, hm] at hrct
  exact hrct.symm

/-- Apply the descent argument with both global orders given by the same
permutation of positions. -/
private theorem via_middle
    {π' π : Blocks.{u,max u v} 𝕋 D} {J' J : Blocks.{u,max u v} 𝕋 B}
    {s : Fin D.length → ℂ} {σ : Equiv.Perm (Fin B.length)}
    {r τ : Equiv.Perm (Fin D.length)}
    {d : InducedMap 𝕋 D π s J 0} {d' : InducedMap 𝕋 D π' s J' 0}
    {d₁ : InducedMap 𝕋 (permutedShape D τ) (permutedBlocks τ π) (permutedParameter τ s)
      (permutedBlocks σ J) (permutedParameter σ 0)}
    (e : BlockEquivalences 𝕋 D π' π) (b : BlockEquivalences 𝕋 B J' J)
    (hD : permutedShape D τ = D) (hδ : HEq (permutedBlocks τ π) π')
    (hs : permutedParameter (B := D) τ s = s)
    (hB : permutedShape B σ = B) (hJ : HEq (permutedBlocks σ J) J') (hd : HEq d₁ d')
    (hm : MiddleRectangle.{u,v} F ψ ν B D J π s σ τ r r d d₁)
    (hp : ∀ A, IsReorderingValue.{u,v} F D π s r ψ ν A → Function.Surjective (d.comp A))
    (hh : ∀ A, IsReorderingValue.{u,v} F D π s r ψ ν A →
      ∀ X, IsReorderingValue.{u,v} F D π' s r ψ ν X →
        RightRectangle.{u,v} F B D J' J π' π s r X A d' d e b)
    (hid : BlockIdentity.{u,v} F ψ ν (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π) (r⁻¹ * τ * r)
      (reorderedEquivalences 𝕋 D π' π e r) (permutedParameter r⁻¹ s)) :
    BlockIdentity.{u,v} F ψ ν B J' J σ b 0 := by
  obtain ⟨⟨U, hU, -⟩, ⟨R, hR, -⟩, ⟨A, hA, -⟩, ⟨A', hA', -⟩, hx⟩ := hm
  have hR' : IsNormalizedTo.{u,v} F ψ ν σ R := ⟨rfl, HEq.rfl, HEq.rfl, R, hR, rfl⟩
  exact descend.{u,v} (π' := π') (π := π) (J' := J') (J := J) (s := s)
    (κ := permutedBlocks τ π) (L := permutedBlocks σ J) (t := permutedParameter (B := D) τ s)
    (r := r) (r' := r) (w := r⁻¹ * τ * r) (σ := σ) (A := A) (A' := A')
    (d := d) (d' := d') (d₁ := d₁) (U := U) (R := R)
    e b hD hδ (heq_of_eq hs) HEq.rfl hB hJ hd hA' hU hR'
    ((hx U R hU hR).2.2 A A' hA hA') (hp A hA) (hh A hA) hid

set_option maxHeartbeats 5000000 in
/-- Apply the middle and right rectangles to the same regular row families,
then descend through the surjective standard projection. -/
theorem coTemperedRows : CoTemperedRowsStatement.{u,v} := by
  intro hid p _ F ψ ν n hn B S δ' δ v₀ Q' Q σ r e T D π' π a J' J H
  let s := firstParameter B S v₀
  let τ := refinedPermutation B S σ
  let q := imageRowMaps.{u,v} F B S δ v₀ Q
  intro hp ht hv hQ hu hr hl
  obtain ⟨ht', hQ', hD, hδ, hs, hJ, hd⟩ := permuted_columns.{u,v} (ν := ν)
    (δ' := δ') (δ := δ) (v₀ := v₀) (Q' := Q') (Q := Q) (σ := σ) hp ht hQ
  have hr' : Antitone (fun i => (s (τ⁻¹ (r i))).re) := by
    change Antitone (fun i => (permutedParameter (B := D) τ s (r i)).re)
    rw [show permutedParameter (B := D) τ s = s from hs]
    exact hr
  have hπ : ∀ i, (π i).representation.IsIrreducible ∧ T.IsTempered (π i).representation := by
    intro i
    have h := ht ((B.flattenBlockEquiv S).symm i).1 ((B.flattenBlockEquiv S).symm i).2
    exact ⟨h.1, h.2.2⟩
  have hsorted := sorted_identity.{u,v} (ν := ν) (D := D) (π' := π') (π := π) (s := s)
    hid hn τ r a hπ hs (firstParameter_im B S v₀) hr hl
  have hproj := (langlandsProjectionOrderedRows.{u,v} F ψ ν hn B S δ v₀ J ht hv hu Q hQ).2.2 r hr
  have hmiddle := middleRectangle.{u,v} F ψ ν B S δ v₀ J ht hv hu q σ r r hr hr'
  have hright := rightRectangle.{u,v} F ψ ν B S δ' δ v₀ Q' Q e r ht' ht
    (fun i => (hv i).antitone) hQ' hQ
  refine ⟨hright.1, fun b hb => ?_⟩
  have heq := eq_of_heq (quotient_is_fromRows.{u,v} (δ := δ) (v₀ := v₀) (Q := Q))
  refine via_middle.{u,v} (ν := ν) (D := D) (π' := π') (π := π) (J' := J') (J := J)
    (s := s) (σ := σ) (r := r) (τ := τ) (d := fromRows.{u,v} F B S δ v₀ J q 0)
    (d' := rowQuotient.{u,v} F B S δ' (rowReversals B S) v₀ Q' 0)
    (d₁ := fromPermutedRows.{u,v} F B S δ v₀ J q σ 0) a b
    hD hδ hs hp.1 hJ hd hmiddle ?_ ?_ hsorted
  · intro A hA
    rw [heq]
    exact (hproj A hA).2.1
  · intro A hA X hX
    rw [heq]
    exact (hright.2 b hb A hA).2 X hX

end Langlands.Endoscopy.UntwistedGL
