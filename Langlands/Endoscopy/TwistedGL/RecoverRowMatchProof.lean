import Langlands.Endoscopy.TwistedGL.RecoverRowMatchStatement
import Langlands.Endoscopy.TwistedGL.MatchedRowsProof
import Langlands.Endoscopy.TwistedGL.StringProjectionProof
import Langlands.Representation.Classification.RegularLanglandsDataUniquenessProof
import Langlands.Representation.Classification.RegularLanglandsHeadExistenceProof
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # Recovering the twisted match on the refined GL Levi -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining Classification

universe u v z

variable {n : ℕ}

section Comparison

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "𝕋" => F.canonicalTopologicalData

/-- The real standard module in one row as ordered tempered Langlands data. -/
private def rowDatum (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} 𝕋 (S i)) (w : ∀ i, Fin (S i).length → ℝ)
    (ht : TemperedRows F B S δ) (hw : ∀ i, StrictAnti (w i)) (i : Fin B.length) :
    F.canonicalTopologicalData.TemperedLanglandsDatum.{max u v,u} (B.size i) where
  shape := S i
  blocks := δ i
  irreducible j := (ht i j).1
  tempered j := (ht i j).2.2
  exponent := w i
  strictAnti := hw i

set_option maxHeartbeats 1600000 in
/-- Recover the ordered sizes and exponents from the equivalence on the outer
Levi. Once the two refinements are identified, the same comparison gives the
individual tempered block equivalences. -/
private theorem recoverRefinement (C B : BlockShape n) (h : C = B)
    (R : BlockRefinement C) (S : BlockRefinement B)
    (ρ : ∀ i, Blocks.{u,max u v} 𝕋 (R i)) (δ : ∀ i, Blocks.{u,max u v} 𝕋 (S i))
    (t : ∀ i, Fin (R i).length → ℝ) (w : ∀ i, Fin (S i).length → ℝ)
    (P : Blocks.{u,max u v} 𝕋 C) (P' J : Blocks.{u,max u v} 𝕋 B) (hp : HEq P P')
    (hρ : TemperedRows F C R ρ) (hδ : TemperedRows F B S δ)
    (ht : ∀ i, StrictAnti (t i)) (hw : ∀ i, StrictAnti (w i))
    (hP : UnitaryRowQuotients F C R ρ t P) (hJ : UnitaryRowQuotients F B S δ w J) :
    letI := F.canonicalTopologicalData.topology
    (B.blockTensor (fun i => (P' i).representation)).Equiv
      (B.blockTensor (fun i => (J i).representation)) →
    (∀ i : Fin C.length, let k := Fin.cast (congrArg BlockShape.length h) i
      ∃ a : Fin (R i).length ≃o Fin (S k).length,
        ∀ j, (R i).size j = (S k).size (a j) ∧ t i j = w k (a j)) ∧
    ∀ δ' : ∀ i, Blocks.{u,max u v} 𝕋 (S i), HEq ρ δ' →
      Nonempty (∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)) := by
  cases h
  cases hp
  let := F.canonicalTopologicalData.topology
  intro e
  let E := F.canonicalTopologicalData.blockIsoOfTensorEquiv C P J
    (fun i => (hP i).1.1) (fun i => (hJ i).1.1) e
  have compare := fun i => glRegularLanglandsDataUniqueness.{u,v} p F 𝕋 (C.size i) (C.positive i)
    (rowDatum.{u,v} F C R ρ t hρ ht i) (rowDatum.{u,v} F C S δ w hδ hw i)
    (P i) (J i) (hP i).1 (hJ i).1 ⟨E i⟩
  constructor
  · intro i
    obtain ⟨a, hs, he⟩ := compare i
    exact ⟨a, fun j => ⟨hs j, (he j).1⟩⟩
  have hRS : R = S := by
    funext i
    obtain ⟨a, hs, _⟩ := compare i
    exact BlockShape.eq_of_orderIso _ _ a hs
  cases hRS
  intro δ' hδ'
  cases hδ'
  refine ⟨fun i => Classical.choice ?_⟩
  obtain ⟨a, hs, he⟩ := compare i
  have ha : a = OrderIso.refl (Fin (R i).length) := Subsingleton.elim _ _
  subst a
  exact ⟨fun j => SmoothRep.equivOfIso (Classical.choice (he j).2)⟩

/-- Matching inner blocks identify the standard modules. Their irreducible
quotients thus agree for all realizations. -/
private theorem outerEquivalences (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} 𝕋 (S i)) (w : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} 𝕋 B) (hδ : TemperedRows F B S δ)
    (hw : ∀ i, StrictAnti (w i)) (hJ' : UnitaryRowQuotients F B S δ' w J')
    (hJ : UnitaryRowQuotients F B S δ w J)
    (e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)) :
    Nonempty (BlockEquivalences 𝕋 B J' J) := by
  let := F.canonicalTopologicalData.topology
  refine ⟨fun i => Classical.choice ?_⟩
  let E := F.canonicalTopologicalData.twistedProductInducedIso (S i) (σ := δ' i) (σ' := δ i)
    (fun j => SmoothRep.mkIso (e i j)) (w i)
  obtain ⟨π, hπ⟩ := glRegularLanglandsHeadExistence.{u,v} p F 𝕋 (B.size i) (B.positive i)
    (rowDatum.{u,v} F B S δ w hδ hw i)
  change IsIrreducibleHead
    (F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (w i)).representation
    π.representation at hπ
  obtain ⟨hi', q', hq'⟩ := (hJ' i).1.of_equiv (SmoothRep.equivOfIso E)
  obtain ⟨hi, q, hq⟩ := (hJ i).1
  obtain ⟨f'⟩ := hπ.nonempty_equiv_of_quotient hi' q' hq'
  obtain ⟨f⟩ := hπ.nonempty_equiv_of_quotient hi q hq
  exact ⟨f'.trans f.symm⟩

end Comparison

namespace Strings

variable {B : BlockShape n} (A : Strings B)

private theorem width_zero_of_absent (k : Fin B.length) (x : ℤ) (hx : x ∉ A.support k) :
    A.width k x = 0 := by
  by_contra h
  obtain ⟨y, hy⟩ := Finset.nonempty_of_sum_ne_zero h
  exact hx (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mp hy⟩)

/-- The ranks of the decreasing rows determine the widths on the support of
both rows. All other widths vanish. -/
private theorem width_of_ordered_match (k i : Fin B.length)
    (a : Fin (A.rows k).length ≃o Fin (A.rows i).length)
    (ha : ∀ j, (A.rows k).size j.rev = (A.rows i).size (a j) ∧
      -A.rowWeights k j.rev = A.rowWeights i (a j)) (x : ℤ) :
    A.width k (-x) = A.width i x := by
  have levels_eq (j : Fin (A.rows k).length) :
      (A.levels k j).val = (A.levels i (a j)).val := by
    have he := (ha j).2
    unfold rowWeights at he
    erw [A.levels_rev, Int.cast_neg, neg_div, neg_neg] at he
    exact Int.cast_injective ((div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp he)
  rw [A.width_neg]
  by_cases hx : x ∈ A.support k
  · obtain ⟨j, hj⟩ := (A.levels k).surjective ⟨x, hx⟩
    have hs : A.width k (A.levels k j.rev).val = A.width i (A.levels i (a j)).val := (ha j).1
    erw [A.levels_rev, A.width_neg, ← levels_eq j, hj] at hs
    exact hs
  have hi : x ∉ A.support i := by
    intro hi
    obtain ⟨r, hr⟩ := (A.levels i).surjective ⟨x, hi⟩
    obtain ⟨j, rfl⟩ := a.surjective r
    have he := levels_eq j
    rw [hr] at he
    change (A.levels k j).val = x at he
    exact hx (he ▸ (A.levels k j).property)
  rw [A.width_zero_of_absent k x hx, A.width_zero_of_absent i x hi]

end Strings

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The twisted match of the inducing Levi recovers the dimensions of opposite
weight spaces and the equivalences on the outer and refined blocks. -/
theorem recoverRowMatch : RecoverRowMatchStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont n _ B A δ σ T U hδ h
  obtain ⟨J₀, hJ₀, hB, P', hp, ⟨e⟩⟩ := h
  let Sθ := thetaRefinement B A.rows
  let δθ := thetaRowBlocks F c hc hcont B A.rows δ
  let wθ := thetaOffsets B A.rows A.rowWeights
  let P := thetaBlocks F c hc hcont B J₀
  obtain ⟨_, _, _, ht, hw, hu, _⟩ := pinnedRows.{u,v,z} F c hc hcont B A.rows δ A.rowWeights J₀
  obtain ⟨hnum, hinner⟩ := recoverRefinement.{u,v} F (permutedShape B.reverse σ) B hB
    (permutedRefinement B.reverse Sθ σ) A.rows (fun i => δθ (σ⁻¹ i)) δ
    (fun i => wθ (σ⁻¹ i)) A.rowWeights (permutedBlocks (B := B.reverse) σ P) P' J₀ hp
    (fun i => ht hδ (σ⁻¹ i)) hδ (fun i => hw A.rowWeights_strictAnti (σ⁻¹ i))
    A.rowWeights_strictAnti (fun i => hu hJ₀ (σ⁻¹ i)) hJ₀ e
  have hm : A.Matches σ := by
    refine ⟨hB, fun i => ?_⟩
    obtain ⟨a, ha⟩ := hnum i
    exact A.width_of_ordered_match (σ⁻¹ i).rev i a ha
  refine ⟨hm, ?_⟩
  intro J hJ q δ' J' q' hq
  obtain ⟨E⟩ := hinner δ' hq.1
  have hrows := (matchedRows.{u,v,z} F c hc hcont A σ hm).2.2 δ J q
  have hJ' := (hrows.2 δ' J' q' hq).2.1 hJ
  exact ⟨outerEquivalences.{u,v} F B A.rows δ' δ A.rowWeights J' J hδ
    A.rowWeights_strictAnti hJ' hJ E, ⟨E⟩⟩

end Langlands.Endoscopy.TwistedGL
