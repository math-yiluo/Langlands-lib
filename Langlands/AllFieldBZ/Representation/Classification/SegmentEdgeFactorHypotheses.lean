import Langlands.AllFieldBZ.Representation.Classification.AdjacentSupercuspidalProductStructureStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeMaps
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.UniformJacquetVanishingProof
import Langlands.AllFieldBZ.Representation.Induction.SingleBlock
import Langlands.Representation.Classification.SegmentEdgeFactorHypotheses

/-! Vanishing and identification of the normalized slot Jacquet modules. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace Langlands.AllFieldBZ.Classification.SegmentEdge

open Langlands.GeneralLinear CategoryTheory
open Langlands.AllFieldBZ.CuspidalSupport (glCuspidalTensor uniformJacquetVanishing)
open Langlands.Classification (twoBlockFactors)
open Langlands.Classification.SegmentEdge
  (merged_size merged_refinement_heq merged_blockEquiv_val slot_length_le)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- A different shape with at least as many blocks as a uniform shape has
some block size indivisible by the common size. -/
private theorem exists_block_not_dvd_of_ne {n r : ℕ} (hr : 0 < r) (B D : BlockShape n)
    (hB : ∀ i, B.size i = r) (hlen : B.length ≤ D.length) (hne : D ≠ B) :
    ∃ i, ¬ r ∣ D.size i := by
  by_contra! hdvd
  have hsize (i : Fin D.length) : r ≤ D.size i := Nat.le_of_dvd (D.positive i) (hdvd i)
  have hBsum : B.length * r = n := by simpa only [hB, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using B.sum_eq
  have hsum : ∑ _i : Fin D.length, r ≤ ∑ i, D.size i := Finset.sum_le_sum fun i _ => hsize i
  have hmul : D.length * r ≤ B.length * r := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      D.sum_eq, ← hBsum] using hsum
  have hlen' : D.length = B.length := le_antisymm (Nat.le_of_mul_le_mul_right hmul hr) hlen
  have heq : ∑ _i : Fin D.length, r = ∑ i, D.size i := by simp [hlen', hBsum, D.sum_eq]
  apply hne (BlockShape.ext_of_size hlen' ?_)
  intro i
  rw [hB]
  exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => hsize i)).mp heq i (Finset.mem_univ i)).symm

section OneBlock

/-- For one block, the actual Jacquet quotient map is an equivalence for the
original action restricted to the actual Levi embedding. -/
def singleBlockNormalizedJacquetEquiv {n : ℕ} (B : BlockShape n) (hB : B.length = 1)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    Representation.Equiv (ρ.comp (B.leviEmbedding F.Carrier))
      (T.normalizedJacquet B ρ) := by
  let f : Representation.IntertwiningMap (ρ.comp (B.leviEmbedding F.Carrier))
      (T.normalizedJacquet B ρ) :=
    { toLinearMap := B.jacquetMk ρ
      isIntertwining' := by
        intro m
        ext v
        change B.jacquetMk ρ (ρ (B.leviEmbedding F.Carrier m) v) =
          T.normalizedJacquet B ρ m (B.jacquetMk ρ v)
        rw [T.normalizedJacquet_mk_eq_inv_halfModulus,
          T.singleBlock_leviHalfModulus B hB, inv_one, one_smul] }
  exact f.ofBijective
    ⟨B.jacquetMk_injective_of_length_le_one F.Carrier hB.le ρ,
      B.jacquetMk_surjective ρ⟩

/-- The normalized Jacquet module along a one-block shape of the normalized
product over that shape is the external tensor of the factors. -/
def singleBlockInducedJacquetEquiv {n : ℕ} (B : BlockShape n) (hB : B.length = 1) :
    letI := T.topology
    ∀ τ : ∀ t : Fin B.length, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size t) F.Carrier),
      ((T.normalizedJacquetFunctor B).obj
          ((T.normalizedProductInductionFunctor B).obj τ)).representation.Equiv
        (FiniteTensor.externalSmoothObject τ).representation := by
  let := T.topology
  intro τ
  let X := (T.normalizedProductInductionFunctor B).obj τ
  let L := B.singleBlockLeviEquiv hB F.Carrier
  let E := (singleBlockNormalizedJacquetEquiv T B hB X.representation).symm.trans
    ((T.singleBlockNormalizedInducedEquiv B hB (B.blockTensor fun t => (τ t).representation)
      (FiniteTensor.isSmooth_external _ fun t => (τ t).property)).precomp
      (B.leviEmbedding F.Carrier))
  refine Representation.Equiv.mk E.toLinearEquiv ?_
  intro m
  have hm : L.symm (B.leviEmbedding F.Carrier m) = m := L.symm_apply_apply m
  have hE := E.isIntertwining' m
  change E.toLinearMap ∘ₗ _ =
    (B.blockTensor fun t => (τ t).representation) (L.symm (B.leviEmbedding F.Carrier m)) ∘ₗ
      E.toLinearMap at hE
  rw [hm] at hE
  exact hE

end OneBlock

section Transport

/-- Transport of a property of a shape with two factor families along an
equality of ranks, with heterogeneously equal shapes and families. -/
theorem shape_family_transport {a b : ℕ} (h : a = b) {B : BlockShape a} {B' : BlockShape b}
    (hB : HEq B B') :
    letI := T.topology
    ∀ {τ υ : ∀ t : Fin B.length, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size t) F.Carrier)}
      {τ' υ' : ∀ t : Fin B'.length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B'.size t) F.Carrier)},
      HEq τ τ' → HEq υ υ' →
      ∀ Q : ∀ (n : ℕ) (C : BlockShape n),
          (∀ t : Fin C.length, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size t) F.Carrier)) →
          (∀ t : Fin C.length, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size t) F.Carrier)) →
            Prop,
        Q a B τ υ → Q b B' τ' υ' := by
  subst h
  obtain rfl := eq_of_heq hB
  intro τ υ τ' υ' hτ hυ Q hQ
  obtain rfl := eq_of_heq hτ
  obtain rfl := eq_of_heq hυ
  exact hQ

end Transport

section Slots

variable {m r : ℕ} (hr : 0 < r) (k : ℕ) (hk : k + 1 < (BlockShape.uniform m r hr).length)

/-- The uniform block factors with blocks `k` and `k + 1` exchanged. -/
abbrev swappedFactors
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier)) :
    letI := T.topology
    ∀ i : Fin (BlockShape.uniform m r hr).length,
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier) :=
  fun i => σ (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ i)

/-- Every proper slot Jacquet module along a shape other than the specified
refinement vanishes for subquotients of the slot product. -/
theorem slot_subquotient_jacquet_subsingleton
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (hσ : letI := T.topology; ∀ i, (σ i).IsIrreducible ∧ IsSupercuspidal (σ i).representation)
    (j : Fin ((BlockShape.uniform m r hr).adjacentMerge k hk).length) :
    letI := T.topology
    ∀ Z : SmoothRep.{0, uF, max uF uV} ℂ
        (GeneralLinear (((BlockShape.uniform m r hr).adjacentMerge k hk).size j) F.Carrier),
      SmoothRep.IsSubquotient Z (slotFamily T (BlockShape.uniform m r hr) k hk σ j) →
      ∀ D : BlockShape (((BlockShape.uniform m r hr).adjacentMerge k hk).size j),
        1 < D.length → D ≠ (BlockShape.uniform m r hr).adjacentRefinement k hk j →
          Subsingleton ((T.normalizedJacquetFunctor D).obj Z) := by
  let := T.topology
  intro Z hZ D hD hne
  let B := BlockShape.uniform m r hr
  let n := (B.adjacentMerge k hk).size j
  let S := B.adjacentRefinement k hk j
  let A (t : Fin S.length) : SupercuspidalRep (F := F.Carrier) (n := S.size t) :=
    ⟨σ (B.adjacentBlockEquiv k hk ⟨j, t⟩), hσ _⟩
  obtain ⟨i, hi⟩ := exists_block_not_dvd_of_ne hr S D (fun _ => rfl)
    (slot_length_le hr k hk j D hD) hne
  exact uniformJacquetVanishing F T n r S D (fun _ => rfl) i hi
    (FiniteTensor.externalSmoothObject (fun t => (A t).obj))
    (glCuspidalTensor.{uV, uF} F T n ((B.adjacentMerge k hk).positive j) S A).2.2 Z hZ

/-- (H2) on an unmerged slot: the Jacquet module of the slot product along its
one-block refinement is the external tensor of its factor. -/
theorem slot_jacquet_equiv_of_ne
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (j : Fin ((BlockShape.uniform m r hr).adjacentMerge k hk).length) (hj : j.val ≠ k) :
    letI := T.topology
    Nonempty (((T.normalizedJacquetFunctor
        ((BlockShape.uniform m r hr).adjacentRefinement k hk j)).obj
          (slotFamily T (BlockShape.uniform m r hr) k hk σ j)).representation.Equiv
      (FiniteTensor.externalSmoothObject (fun t =>
        σ ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk ⟨j, t⟩))).representation) :=
  ⟨singleBlockInducedJacquetEquiv T _
    ((BlockShape.uniform m r hr).adjacentRefinement_length_of_ne k hk j hj) _⟩

/-- Away from the merged slot, exchanging blocks `k` and `k + 1` does not change
the factors of a slot. -/
theorem swappedFactors_slot_of_ne
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (j : Fin ((BlockShape.uniform m r hr).adjacentMerge k hk).length) (hj : j.val ≠ k) :
    (fun t => swappedFactors T hr k hk σ
        ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk ⟨j, t⟩)) =
      (fun t => σ ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk ⟨j, t⟩)) := by
  funext t
  have ht : t.val = 0 := by
    have h1 := (BlockShape.uniform m r hr).adjacentRefinement_length_of_ne k hk j hj
    have := t.isLt
    omega
  have hv := (BlockShape.uniform m r hr).adjacentBlockEquiv_val k hk ⟨j, t⟩
  dsimp only at hv
  have h1 : ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk ⟨j, t⟩).val ≠ k := by
    rw [hv, ht]
    split_ifs <;> omega
  have h2 : ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk ⟨j, t⟩).val ≠ k + 1 := by
    rw [hv, ht]
    split_ifs with h <;> omega
  show σ (Equiv.swap _ _ _) = _
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
    (fun h => h2 (congrArg Fin.val h))]

/-- (H2) on an unmerged slot, against the exchanged factors. -/
theorem slot_jacquet_equiv_swapped_of_ne
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (j : Fin ((BlockShape.uniform m r hr).adjacentMerge k hk).length) (hj : j.val ≠ k) :
    letI := T.topology
    Nonempty (((T.normalizedJacquetFunctor
        ((BlockShape.uniform m r hr).adjacentRefinement k hk j)).obj
          (slotFamily T (BlockShape.uniform m r hr) k hk σ j)).representation.Equiv
      (FiniteTensor.externalSmoothObject (fun t => swappedFactors T hr k hk σ
        ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk ⟨j, t⟩))).representation) := by
  rw [swappedFactors_slot_of_ne T hr k hk σ j hj]
  exact slot_jacquet_equiv_of_ne T hr k hk σ j hj

/-- The factors of the merged slot are the two-block factors `(ρ, ρ')` when
`σ_k = ρ` and `σ_(k+1) = ρ'`. -/
theorem merged_factors_heq
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (ρ ρ' : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier))
    (hρ : letI := T.topology; σ ⟨k, by omega⟩ = ρ)
    (hρ' : letI := T.topology; σ ⟨k + 1, hk⟩ = ρ') :
    letI := T.topology
    HEq (twoBlockFactors hr hr ρ ρ')
      (fun t => σ ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk
        ⟨(BlockShape.uniform m r hr).adjacentMergeIndex k hk, t⟩)) := by
  have hl : (Shahidi.twoBlocks r r hr hr).length =
      ((BlockShape.uniform m r hr).adjacentRefinement k hk
        ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)).length :=
    ((BlockShape.uniform m r hr).adjacentRefinement_length_merged k hk).symm
  refine Function.hfunext (congrArg Fin hl) fun a a' haa' => ?_
  have hval : a.val = a'.val := (Fin.heq_ext_iff hl).mp haa'
  have hv : ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk
      ⟨(BlockShape.uniform m r hr).adjacentMergeIndex k hk, a'⟩).val = k + a.val := by
    rw [merged_blockEquiv_val hr k hk a', hval]
  fin_cases a
  · have he : (BlockShape.uniform m r hr).adjacentBlockEquiv k hk
        ⟨(BlockShape.uniform m r hr).adjacentMergeIndex k hk, a'⟩ = ⟨k, by omega⟩ :=
      Fin.ext (hv.trans rfl)
    exact (heq_of_eq hρ).symm.trans (congr_arg_heq σ he).symm
  · have he : (BlockShape.uniform m r hr).adjacentBlockEquiv k hk
        ⟨(BlockShape.uniform m r hr).adjacentMergeIndex k hk, a'⟩ = ⟨k + 1, hk⟩ :=
      Fin.ext (hv.trans rfl)
    exact (heq_of_eq hρ').symm.trans (congr_arg_heq σ he).symm

/-- The exchanged factors of the merged slot are the two-block factors
`(ρ', ρ)` when `σ_k = ρ` and `σ_(k+1) = ρ'`. -/
theorem merged_swappedFactors_heq
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (ρ ρ' : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier))
    (hρ : letI := T.topology; σ ⟨k, by omega⟩ = ρ)
    (hρ' : letI := T.topology; σ ⟨k + 1, hk⟩ = ρ') :
    letI := T.topology
    HEq (twoBlockFactors hr hr ρ' ρ)
      (fun t => swappedFactors T hr k hk σ ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk
        ⟨(BlockShape.uniform m r hr).adjacentMergeIndex k hk, t⟩)) := by
  refine merged_factors_heq T hr k hk (swappedFactors T hr k hk σ) ρ' ρ ?_ ?_
  · show σ (Equiv.swap _ _ _) = ρ'
    rw [Equiv.swap_apply_left]
    exact hρ'
  · show σ (Equiv.swap _ _ _) = ρ
    rw [Equiv.swap_apply_right]
    exact hρ

/-- The merged slot product has a nonzero proper invariant subspace by the
adjacent two-block product theorem. -/
theorem exists_merged_proper_subrepresentation
    (hcomp : AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T)
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r))
    (hρ : letI := T.topology; σ ⟨k, by omega⟩ = ρ.obj)
    (hρ' : letI := T.topology; σ ⟨k + 1, hk⟩ = ρ'.obj)
    (hadj : letI := T.topology
      ρ'.isoClass = T.supercuspidalClassRealPowerTwist r 1 ρ.isoClass ∨
        ρ.isoClass = T.supercuspidalClassRealPowerTwist r 1 ρ'.isoClass) :
    letI := T.topology
    let P := slotFamily T (BlockShape.uniform m r hr) k hk σ
      ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)
    ∃ W : Subrepresentation P.representation, W ≠ ⊥ ∧ W ≠ ⊤ := by
  let := T.topology
  have hτ := merged_factors_heq T hr k hk σ ρ.obj ρ'.obj hρ hρ'
  exact shape_family_transport T (merged_size hr k hk) (merged_refinement_heq hr k hk) hτ hτ
    (fun _ C τ _ =>
      ∃ W : Subrepresentation ((T.normalizedProductInductionFunctor C).obj τ).representation,
        W ≠ ⊥ ∧ W ≠ ⊤)
    (hcomp r hr ρ ρ' hadj).2.1.exists

/-- The merged slot quotient has the reversed two-block Jacquet tensor by the
adjacent two-block product theorem. -/
theorem merged_quotient_jacquet_equiv
    (hjac : AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T)
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r))
    (hρ : letI := T.topology; σ ⟨k, by omega⟩ = ρ.obj)
    (hρ' : letI := T.topology; σ ⟨k + 1, hk⟩ = ρ'.obj)
    (hadj : letI := T.topology
      ρ'.isoClass = T.supercuspidalClassRealPowerTwist r 1 ρ.isoClass ∨
        ρ.isoClass = T.supercuspidalClassRealPowerTwist r 1 ρ'.isoClass) :
    letI := T.topology
    let B := BlockShape.uniform m r hr
    let j := B.adjacentMergeIndex k hk
    let P := slotFamily T B k hk σ j
    let S := B.adjacentRefinement k hk j
    ∀ W : Subrepresentation P.representation, W ≠ ⊥ → W ≠ ⊤ →
      Nonempty (((T.normalizedJacquetFunctor S).obj
          (SmoothRep.quotient P W)).representation.Equiv
        (FiniteTensor.externalSmoothObject (fun t => swappedFactors T hr k hk σ
          (B.adjacentBlockEquiv k hk ⟨j, t⟩))).representation) := by
  let := T.topology
  exact shape_family_transport T (merged_size hr k hk) (merged_refinement_heq hr k hk)
    (merged_factors_heq T hr k hk σ ρ.obj ρ'.obj hρ hρ')
    (merged_swappedFactors_heq T hr k hk σ ρ.obj ρ'.obj hρ hρ')
    (fun _ C τ υ =>
      let P := (T.normalizedProductInductionFunctor C).obj τ
      ∀ W : Subrepresentation P.representation, W ≠ ⊥ → W ≠ ⊤ →
        Nonempty (((T.normalizedJacquetFunctor C).obj
            (SmoothRep.quotient P W)).representation.Equiv
          (FiniteTensor.externalSmoothObject υ).representation))
    (fun W h0 h1 => ((hjac r hr ρ ρ' hadj).2.2 W h0 h1).2.2.2)

end Slots

end Langlands.AllFieldBZ.Classification.SegmentEdge
