import Langlands.Endoscopy.TwistedGL.MatchedRowsStatement
import Langlands.Endoscopy.TwistedGL.OrderedWeylProof
import Langlands.Endoscopy.TwistedGL.PinnedRowsProof
import Langlands.Representation.NormalizedIntertwining.RefinementTargetCast

/-! # Matching the row projections after the twisted permutation -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining

universe u v z

variable {n : ℕ}

/-- Test equality of two refinements with real parameters at corresponding indices. -/
private theorem rows_ext {C D : BlockShape n} (h : C = D)
    (S : BlockRefinement C) (R : BlockRefinement D)
    (v : ∀ i, Fin (S i).length → ℝ) (w : ∀ i, Fin (R i).length → ℝ)
    (hl : ∀ i, (S i).length = (R (Fin.cast (congrArg BlockShape.length h) i)).length)
    (hs : ∀ i a, (S i).size a =
      (R (Fin.cast (congrArg BlockShape.length h) i)).size (Fin.cast (hl i) a))
    (hv : ∀ i a, v i a = w (Fin.cast (congrArg BlockShape.length h) i) (Fin.cast (hl i) a)) :
    HEq S R ∧ HEq v w := by
  cases h
  have he : S = R := funext fun i => BlockShape.ext_of_size (hl i) (hs i)
  cases he
  exact ⟨HEq.rfl, heq_of_eq (funext fun i => funext fun a => hv i a)⟩

namespace Strings

variable {B : BlockShape n} (A : Strings B)

private theorem support_iff_width_pos (i : Fin B.length) (a : ℤ) :
    a ∈ A.support i ↔ 0 < A.width i a := by
  constructor
  · intro ha
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ha
    exact Finset.sum_pos (fun y _ => A.dimension_pos i y.1)
      ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
  · intro hp
    obtain ⟨x, hx⟩ := Finset.nonempty_of_sum_ne_zero hp.ne'
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mp hx⟩

private theorem level_of_support_eq {i j : Fin B.length} (h : A.support i = A.support j)
    (a : Fin (A.rows i).length) :
    (A.levels i a).val = (A.levels j (a.cast (congrArg Finset.card h))).val := by
  suffices aux : ∀ {s t : Finset ℤ} (h : s = t) (a : Fin s.card),
      (s.orderIsoOfFin rfl a.rev).val =
        (t.orderIsoOfFin rfl (a.cast (congrArg Finset.card h)).rev).val from aux h a
  rintro s t rfl a
  rfl

/-- Reflection inside the source row negates its level. The matching hypothesis
then identifies the width in that slot with the target width. -/
theorem matches_rows (σ : Equiv.Perm (Fin B.length)) (h : A.Matches σ) :
    HEq (permutedRefinement B.reverse A.thetaRows σ) A.rows ∧
    HEq (fun i : Fin B.length => thetaOffsets B A.rows A.rowWeights (σ⁻¹ i)) A.rowWeights := by
  have hs (i : Fin B.length) : A.support (σ⁻¹ i).rev = A.support i := by
    ext a
    rw [A.support_iff_width_pos, A.support_iff_width_pos, ← h.2 i a, A.width_neg]
  have hl (i : Fin B.length) := congrArg Finset.card (hs i)
  refine rows_ext h.1 (permutedRefinement B.reverse A.thetaRows σ) A.rows
    (fun i => thetaOffsets B A.rows A.rowWeights (σ⁻¹ i)) A.rowWeights hl ?_ ?_
  · intro i a
    change A.width (σ⁻¹ i).rev (A.levels (σ⁻¹ i).rev a.rev).val =
      A.width i (A.levels i (a.cast (hl i))).val
    erw [A.levels_rev, A.level_of_support_eq (hs i), h.2]
  · intro i a
    change -A.rowWeights (σ⁻¹ i).rev a.rev = A.rowWeights i (a.cast (hl i))
    unfold rowWeights
    erw [A.levels_rev, A.level_of_support_eq (hs i), Int.cast_neg, neg_div, neg_neg]
    rfl

end Strings

section Transport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "𝕋" => F.canonicalTopologicalData

/-- If two realizations of induction in stages agree on sections up to transport,
so do the maps obtained by precomposing a fixed map with their inverses. -/
private theorem comp_symm_heq {C D D' : BlockShape n}
    {π : Blocks.{u,max u v} 𝕋 D} {π' : Blocks.{u,max u v} 𝕋 D'}
    {s : Fin D.length → ℂ} {s' : Fin D'.length → ℂ}
    (hD : D = D') (hπ : HEq π π') (hs : HEq s s')
    {Y J : Blocks.{u,max u v} 𝕋 C} (r : InducedMap 𝕋 C Y 0 J 0) :
    letI := F.canonicalTopologicalData.topology
    ∀ (e : (induced 𝕋 C Y 0).representation.Equiv (induced 𝕋 D π s).representation)
      (e' : (induced 𝕋 C Y 0).representation.Equiv (induced 𝕋 D' π' s').representation),
      (∀ f, HEq (e f) (e' f)) →
      HEq (r.comp e.symm.toIntertwiningMap) (r.comp e'.symm.toIntertwiningMap) := by
  cases hD
  cases hπ
  cases hs
  let := F.canonicalTopologicalData.topology
  intro e e' he
  have heq : e = e' := Representation.Equiv.ext (funext fun f => eq_of_heq (he f))
  cases heq
  rfl

variable (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)) (v : ∀ i, Fin (S i).length → ℝ)
    (J : Blocks.{u,max u v} F.canonicalTopologicalData B) (q : RowMaps F B S δ v J)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
/-- Induce the permuted family of maps directly in the permuted refinement. -/
theorem fromPermutedRows_heq (σ : Equiv.Perm (Fin B.length)) :
    HEq (fromPermutedRows.{u,v} F B S δ v J q σ 0)
      (fromRows.{u,v} F (permutedShape B σ) (permutedRefinement B S σ)
        (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) (permutedBlocks σ J)
        (fun i => q (σ⁻¹ i)) 0) := by
  let := F.canonicalTopologicalData.topology
  let Y := refinedBlocks 𝕋 B S δ v
  let e := refinementSourceEquiv 𝕋 (permutedShape B σ) (permutedRefinement B S σ)
    (permutedBlocks σ Y) (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i))
    (permutedParameter σ 0) (fun _ => Iso.refl _)
  let e' := refinementTargetEquiv 𝕋 B S σ Y δ v 0 (fun _ => Iso.refl _)
  let r := inducedBlockMap (T := 𝕋) (B := permutedShape B σ)
    (π := permutedBlocks σ Y) (π' := permutedBlocks σ J) (fun i => q (σ⁻¹ i)) 0
  refine (comp_symm_heq.{u,v} F (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq B S σ 𝕋 δ) (permutedFlatten_parameter_heq B S σ v 0)
    r e e' ?_).symm
  intro f
  have he := refinementTargetEquiv_eq_inducedCast.{u,max u v} 𝕋 B S σ Y δ v 0 (fun _ => Iso.refl _) f
  refine (HEq.trans (heq_of_eq he) ?_).symm
  exact inducedCast_heq 𝕋 (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq B S σ 𝕋 δ) (permutedFlatten_parameter_heq B S σ v 0) (e f)

set_option maxHeartbeats 1200000 in
/-- Transport the whole family along equality of the row shapes and exponents.
Keeping the maps together with their source and target data fixes their casts. -/
private theorem transport_rows (D : BlockShape n) (R : BlockRefinement D)
    (w : ∀ i, Fin (R i).length → ℝ) (hB : B = D) (hS : HEq S R) (hv : HEq v w) :
    (∃ (δ' : ∀ i, Blocks.{u,max u v} 𝕋 (R i)) (J' : Blocks.{u,max u v} 𝕋 D)
      (q' : RowMaps F D R δ' w J'), HEq δ δ' ∧ HEq J J' ∧ HEq q q') ∧
    ∀ (δ' : ∀ i, Blocks.{u,max u v} 𝕋 (R i)) (J' : Blocks.{u,max u v} 𝕋 D)
      (q' : RowMaps F D R δ' w J'), HEq δ δ' → HEq J J' → HEq q q' →
      (TemperedRows F B S δ → TemperedRows F D R δ') ∧
      (UnitaryRowQuotients F B S δ v J → UnitaryRowQuotients F D R δ' w J') ∧
      ((∀ i, Function.Surjective (q i)) → ∀ i, Function.Surjective (q' i)) ∧
      HEq (firstBlocks F B S δ) (firstBlocks F D R δ') ∧
      HEq (firstParameter B S v) (firstParameter D R w) ∧
      HEq (fromRows.{u,v} F B S δ v J q 0) (fromRows.{u,v} F D R δ' w J' q' 0) := by
  cases hB
  cases hS
  cases hv
  refine ⟨⟨δ, J, q, HEq.rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
  intro δ' J' q' hδ hJ hq
  cases hδ
  cases hJ
  cases hq
  exact ⟨id, id, id, HEq.rfl, HEq.rfl, HEq.rfl⟩

end Transport

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
/-- Match the reversed, permuted rows and their induced projections in the first order. -/
theorem matchedRows : MatchedRowsStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont n B A σ hm
  obtain ⟨hS, hv⟩ := A.matches_rows σ hm
  refine ⟨hS, hv, ?_⟩
  intro δ J q H
  let Sθ := thetaRefinement B A.rows
  let δθ := thetaRowBlocks F c hc hcont B A.rows δ
  let vθ := thetaOffsets B A.rows A.rowWeights
  let Jθ := thetaBlocks F c hc hcont B J
  obtain ⟨_, _, _, ht, _, hu, hmaps⟩ :=
    pinnedRows.{u,v,z} F c hc hcont B A.rows δ A.rowWeights J
  obtain ⟨hun, hsurj⟩ := hmaps q
  obtain ⟨qθ, hqθ, huniq⟩ := hun
  obtain ⟨hex, htr⟩ := transport_rows.{u,v} F (permutedShape B.reverse σ)
    (permutedRefinement B.reverse Sθ σ) (fun i => δθ (σ⁻¹ i)) (fun i => vθ (σ⁻¹ i))
    (permutedBlocks (B := B.reverse) (T := F.canonicalTopologicalData) σ Jθ)
    (fun i => qθ (σ⁻¹ i)) B A.rows A.rowWeights hm.1 hS hv
  constructor
  · obtain ⟨δ', J', q', hδ, hJ, hq⟩ := hex
    exact ⟨δ', J', q', hδ, hJ, qθ, hqθ, hq⟩
  intro δ' J' q' h
  obtain ⟨hδ, hJ, q₁, h₁, he⟩ := h
  have hq₁ : q₁ = qθ := huniq q₁ h₁
  subst q₁
  obtain ⟨ht', hu', hs', hb, hp, hd⟩ := htr δ' J' q' hδ hJ he
  refine ⟨fun ht₀ => ht' (fun i => ht ht₀ (σ⁻¹ i)),
    fun hu₀ => hu' (fun i => hu hu₀ (σ⁻¹ i)),
    fun hs₀ => hs' (fun i => (hsurj qθ hqθ).1 hs₀ (σ⁻¹ i)), ?_⟩
  refine ⟨(permutedFlatten_family_heq B.reverse Sθ σ F.canonicalTopologicalData δθ).symm.trans hb,
    (permutedFlatten_parameter_heq B.reverse Sθ σ vθ 0).symm.trans hp, ?_⟩
  intro q₂ h₂
  have hq₂ : q₂ = qθ := huniq q₂ h₂
  subst q₂
  exact (fromPermutedRows_heq.{u,v} F B.reverse Sθ δθ vθ Jθ qθ σ).trans hd

end Langlands.Endoscopy.TwistedGL
