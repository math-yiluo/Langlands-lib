import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.Shahidi.TwoBlocks

/-!
# Adjacent exchanges from exchanges of two blocks

The normalized operator of the transposition of two adjacent blocks is holomorphic wherever
the normalized operator of the exchange of these two blocks alone is: group the two blocks
into one block and apply the block-diagonal stages theorem.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

end Transport

section Casts

theorem shape_heq_of_size {N N' : ℕ} (B : BlockShape N) (B' : BlockShape N') (hN : N = N')
    (hl : B.length = B'.length) (hs : ∀ i, B.size i = B'.size (Fin.cast hl i)) : HEq B B' := by
  subst hN
  exact heq_of_eq (BlockShape.ext_of_size hl hs)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

theorem blocks_heq_of_shape_heq {N N' : ℕ} {B : BlockShape N} {B' : BlockShape N'}
    (hN : N = N') (hB : HEq B B') (hl : B.length = B'.length)
    (π : Blocks.{uF, uV} T B) (π' : Blocks.{uF, uV} T B')
    (h : ∀ i, HEq (π i) (π' (Fin.cast hl i))) : HEq π π' := by
  subst hN
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (funext fun i => eq_of_heq (h i))

theorem perm_heq_of_length {n m : ℕ} (hl : n = m) (σ : Equiv.Perm (Fin n))
    (σ' : Equiv.Perm (Fin m)) (h : ∀ i, (σ i : ℕ) = σ' (Fin.cast hl i)) : HEq σ σ' := by
  subst hl
  exact heq_of_eq (Equiv.ext fun i => Fin.ext (h i))

theorem param_heq_of_length {n m : ℕ} (hl : n = m) (s : Fin n → ℂ) (s' : Fin m → ℂ)
    (h : ∀ i, s i = s' (Fin.cast hl i)) : HEq s s' := by
  subst hl
  exact heq_of_eq (funext h)

end Casts

section Merge

variable {N : ℕ} (D : BlockShape N) (j : ℕ) (h : j + 1 < D.length)

theorem flatten_adjacentMerge_length :
    ((D.adjacentMerge j h).flatten (D.adjacentRefinement j h)).length = D.length :=
  D.sum_adjacentInnerLength j h

theorem flattenBlockEquiv_adjacent_val
    (q : (i : Fin (D.adjacentMerge j h).length) × Fin (D.adjacentRefinement j h i).length) :
    (((D.adjacentMerge j h).flattenBlockEquiv (D.adjacentRefinement j h) q :
        Fin ((D.adjacentMerge j h).flatten (D.adjacentRefinement j h)).length) : ℕ) =
      q.1.val + q.2.val + if j < q.1.val then 1 else 0 := by
  rw [← D.adjacentBlockEquiv_val j h q]
  rfl

theorem adjacentBlockEquiv_flatten_symm
    (k : Fin ((D.adjacentMerge j h).flatten (D.adjacentRefinement j h)).length) :
    D.adjacentBlockEquiv j h
        (((D.adjacentMerge j h).flattenBlockEquiv (D.adjacentRefinement j h)).symm k) =
      Fin.cast (flatten_adjacentMerge_length D j h) k := by
  apply Fin.ext
  rw [D.adjacentBlockEquiv_val j h, ← flattenBlockEquiv_adjacent_val, Equiv.apply_symm_apply,
    Fin.val_cast]

theorem flatten_adjacentMerge :
    (D.adjacentMerge j h).flatten (D.adjacentRefinement j h) = D :=
  BlockShape.ext_of_size (flatten_adjacentMerge_length D j h) fun k =>
    congrArg D.size (adjacentBlockEquiv_flatten_symm D j h k)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The blocks inside the merged blocks. -/
def adjacentInnerBlocks (J : Blocks.{uF, uV} T D) (m : Fin (D.adjacentMerge j h).length) :
    Blocks.{uF, uV} T (D.adjacentRefinement j h m) :=
  fun k => J (D.adjacentBlockEquiv j h ⟨m, k⟩)

/-- The parameters inside the merged blocks. -/
def adjacentInnerParameter (s : Fin D.length → ℂ) (m : Fin (D.adjacentMerge j h).length) :
    Fin (D.adjacentRefinement j h m).length → ℂ :=
  fun k => s (D.adjacentBlockEquiv j h ⟨m, k⟩)

theorem flattened_adjacentInnerBlocks_heq (J : Blocks.{uF, uV} T D) :
    HEq (Parabolic.flattenedSmoothFamily F T (D.adjacentMerge j h) (D.adjacentRefinement j h)
      (adjacentInnerBlocks D j h T J)) J := by
  refine blocks_heq_of_shape_heq T rfl (heq_of_eq (flatten_adjacentMerge D j h))
    (flatten_adjacentMerge_length D j h) _ _ fun k => ?_
  change HEq (J (D.adjacentBlockEquiv j h
    (((D.adjacentMerge j h).flattenBlockEquiv (D.adjacentRefinement j h)).symm k))) _
  rw [adjacentBlockEquiv_flatten_symm]

theorem flat_adjacentInnerParameter_heq (s : Fin D.length → ℂ) :
    HEq (flatParameter (D.adjacentMerge j h) (D.adjacentRefinement j h)
      (adjacentInnerParameter D j h s)) s := by
  refine param_heq_of_length (flatten_adjacentMerge_length D j h) _ _ fun k => ?_
  change s (D.adjacentBlockEquiv j h
    (((D.adjacentMerge j h).flattenBlockEquiv (D.adjacentRefinement j h)).symm k)) = _
  rw [adjacentBlockEquiv_flatten_symm]

theorem blockDiagonal_revPerm_heq_swap :
    HEq (blockDiagonalPermutation (D.adjacentMerge j h) (D.adjacentRefinement j h)
      (fun _ => Fin.revPerm)) (Equiv.swap (⟨j, by omega⟩ : Fin D.length) ⟨j + 1, h⟩) := by
  refine perm_heq_of_length (flatten_adjacentMerge_length D j h) _ _ fun k => ?_
  obtain ⟨⟨m, a⟩, rfl⟩ :=
    ((D.adjacentMerge j h).flattenBlockEquiv (D.adjacentRefinement j h)).surjective k
  rw [blockDiagonalPermutation_apply, flattenBlockEquiv_adjacent_val]
  have ha := a.isLt
  have hm := m.isLt
  change a.val < if m.val = j then 2 else 1 at ha
  change m.val < D.length - 1 at hm
  have hk := flattenBlockEquiv_adjacent_val D j h ⟨m, a⟩
  set k := (D.adjacentMerge j h).flattenBlockEquiv (D.adjacentRefinement j h) ⟨m, a⟩
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev] at hk ⊢
  have hlen : (D.adjacentRefinement j h m).length = if m.val = j then 2 else 1 := rfl
  split_ifs at ha hk hlen ⊢ <;> simp only [Fin.val_cast] at * <;> omega

end Merge

section Holomorphy

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (D : BlockShape N) (j : ℕ) (h : j + 1 < D.length)

/-- The reversal of a single block is the identity, whose normalized operator is holomorphic
everywhere. -/
theorem adjacentInner_holomorphic_of_ne
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData D)
    (hJ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible)
    (s : Fin D.length → ℂ) (m : Fin (D.adjacentMerge j h).length) (hm : m.val ≠ j) :
    IsNormalizedHolomorphicAt F ψ ν Fin.revPerm
      (adjacentInnerBlocks D j h F.canonicalTopologicalData J m)
      (adjacentInnerParameter D j h s m) := by
  have hlen := D.adjacentRefinement_length_of_ne j h m hm
  have h1 : (Fin.revPerm : Equiv.Perm (Fin (D.adjacentRefinement j h m).length)) = 1 := by
    ext a
    have ha := a.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev, Equiv.Perm.coe_one, id_eq]
    omega
  obtain ⟨P, hP, hreg⟩ := exists_identity_presentation (ψ := ψ) (ν := ν)
    (B := D.adjacentRefinement j h m)
    (π := adjacentInnerBlocks D j h F.canonicalTopologicalData J m)
    unnormalizedPresentationExistence_proof.{uF, uV} (fun k => hJ _) Fin.revPerm h1
  exact ⟨P, hP, (hreg _).1⟩

/-- The exchange of the two merged blocks, from a two-block datum with the same blocks and
parameters. -/
theorem adjacentInner_holomorphic_merged
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : D.size ⟨j, by omega⟩ = n₁) (h₂ : D.size ⟨j + 1, h⟩ = n₂)
    (J₂ : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂))
    (hJ₀ : HEq (J₂ 0) (J ⟨j, by omega⟩)) (hJ₁ : HEq (J₂ 1) (J ⟨j + 1, h⟩))
    (s₂ : Fin 2 → ℂ) (hs₀ : s₂ 0 = s ⟨j, by omega⟩) (hs₁ : s₂ 1 = s ⟨j + 1, h⟩)
    (hpair : IsNormalizedHolomorphicAt F ψ ν (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂)
      (Equiv.swap 0 1) J₂ s₂) :
    IsNormalizedHolomorphicAt F ψ ν Fin.revPerm
      (adjacentInnerBlocks D j h F.canonicalTopologicalData J (D.adjacentMergeIndex j h))
      (adjacentInnerParameter D j h s (D.adjacentMergeIndex j h)) := by
  let mI := D.adjacentMergeIndex j h
  have hlen2 : (D.adjacentRefinement j h mI).length = 2 := D.adjacentRefinement_length_merged j h
  have hl : (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂).length = (D.adjacentRefinement j h mI).length :=
    (D.adjacentRefinement_length_merged j h).symm
  have hlab (k : Fin (D.adjacentRefinement j h mI).length) :
      D.adjacentBlockEquiv j h ⟨mI, k⟩ = ⟨j + k.val, by
        have := k.isLt
        omega⟩ := by
    apply Fin.ext
    rw [D.adjacentBlockEquiv_val j h]
    simp [mI]
  have hN : n₁ + n₂ = (D.adjacentMerge j h).size mI := by
    rw [D.adjacentMerge_size_merged j h, h₁, h₂]
  have hB : HEq (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (D.adjacentRefinement j h mI) := by
    refine shape_heq_of_size _ _ hN hl fun i => ?_
    rw [D.adjacentRefinement_size_merged j h]
    fin_cases i
    · exact h₁.symm
    · exact h₂.symm
  refine isNormalizedHolomorphicAt_of_heq (ψ := ψ) (ν := ν) hN hB ?_ ?_ ?_ hpair
  · refine perm_heq_of_length hl _ _ fun i => ?_
    fin_cases i
    · simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
      change 1 = _
      omega
    · simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
      change 0 = _
      omega
  · refine blocks_heq_of_shape_heq _ hN hB hl _ _ fun i => ?_
    change HEq _ (J (D.adjacentBlockEquiv j h ⟨mI, Fin.cast hl i⟩))
    rw [hlab]
    fin_cases i
    · exact hJ₀
    · exact hJ₁
  · refine param_heq_of_length hl _ _ fun i => ?_
    change _ = s (D.adjacentBlockEquiv j h ⟨mI, Fin.cast hl i⟩)
    rw [hlab]
    fin_cases i
    · exact hs₀
    · exact hs₁

/-- Normalized operators of adjacent transpositions from those of two blocks: the exchange of
the blocks `j` and `j + 1` is holomorphic at `s` when the exchange of these two blocks alone
is holomorphic at their two parameters. -/
theorem adjacentSwap_isNormalizedHolomorphicAt
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData D)
    (hJ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible)
    (s : Fin D.length → ℂ)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : D.size ⟨j, by omega⟩ = n₁) (h₂ : D.size ⟨j + 1, h⟩ = n₂)
    (J₂ : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂))
    (hJ₀ : HEq (J₂ 0) (J ⟨j, by omega⟩)) (hJ₁ : HEq (J₂ 1) (J ⟨j + 1, h⟩))
    (s₂ : Fin 2 → ℂ) (hs₀ : s₂ 0 = s ⟨j, by omega⟩) (hs₁ : s₂ 1 = s ⟨j + 1, h⟩)
    (hpair : IsNormalizedHolomorphicAt F ψ ν (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂)
      (Equiv.swap 0 1) J₂ s₂) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap (⟨j, by omega⟩ : Fin D.length) ⟨j + 1, h⟩) J s := by
  have hgroup (m : Fin (D.adjacentMerge j h).length) :
      IsNormalizedHolomorphicAt F ψ ν Fin.revPerm
        (adjacentInnerBlocks D j h F.canonicalTopologicalData J m)
        (adjacentInnerParameter D j h s m) := by
    by_cases hm : m.val = j
    · obtain rfl : m = D.adjacentMergeIndex j h := Fin.ext hm
      exact adjacentInner_holomorphic_merged ψ ν D j h J s hn₁ hn₂ h₁ h₂ J₂ hJ₀ hJ₁ s₂ hs₀ hs₁
        hpair
    · exact adjacentInner_holomorphic_of_ne ψ ν D j h J hJ s m hm
  have hst := blockDiagonalHolomorphy.{uF, uV} p F ψ ν (D.adjacentMerge j h)
    (D.adjacentRefinement j h) (adjacentInnerBlocks D j h F.canonicalTopologicalData J)
    (fun m k => hJ _) (fun _ => Fin.revPerm) (adjacentInnerParameter D j h s) hgroup
  exact isNormalizedHolomorphicAt_of_heq (ψ := ψ) (ν := ν) rfl (heq_of_eq (flatten_adjacentMerge D j h))
    (blockDiagonal_revPerm_heq_swap D j h)
    (flattened_adjacentInnerBlocks_heq D j h F.canonicalTopologicalData J) (flat_adjacentInnerParameter_heq D j h s) hst

end Holomorphy

end Langlands.NormalizedIntertwining
