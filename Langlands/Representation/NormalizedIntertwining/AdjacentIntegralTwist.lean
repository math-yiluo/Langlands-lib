import Langlands.Group.GL.AdjacentMerge
import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # Parameter shifts for the adjacent intertwining integral -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {N : ℕ}

private theorem determinant_reindex {a b : ℕ} (e : Fin a ≃ Fin b)
    (g : GeneralLinear a F.Carrier) : determinant (reindex e g) = determinant g := by
  apply Units.ext
  change (Matrix.reindex e e g.val).det = g.val.det
  rw [Matrix.det_reindex_self]

section Refinement

variable {C D : BlockShape N} (S : BlockRefinement D)
  (e : ((i : Fin D.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  (hc : ∀ (i : Fin D.length) (k : Fin (S i).length) (x : Fin ((S i).size k)),
    D.index i ((S i).index k x) = C.index (e ⟨i, k⟩) (Fin.cast (hs ⟨i, k⟩) x))

include hc

private theorem parabolicTwist_refinement (v : Fin D.length → ℂ) (q : C.parabolic F.Carrier) :
    ∃ q' : D.parabolic F.Carrier, q'.val = q.val ∧
      parabolicTwist T C (fun b => v (e.symm b).1) q = parabolicTwist T D v q' := by
  let R := F.Carrier
  have hcomp : q.val ∈ Parabolic.composedParabolic R D S :=
    (BlockShape.parabolicRefinementEquiv C D S e hs R hc q).property
  obtain ⟨hq, hinner⟩ :=
    (Parabolic.mem_leviPreimage_iff R D (refinedParabolic R D S) q.val).mp hcomp
  let q' : D.parabolic R := ⟨q.val, hq⟩
  refine ⟨q', rfl, ?_⟩
  change (∏ b, T.determinantComplexPower (C.size b) (v (e.symm b).1)
    (C.leviProjection R q b)) = ∏ i,
      T.determinantComplexPower (D.size i) (v i) (D.leviProjection R q' i)
  calc
    _ = ∏ a : (i : Fin D.length) × Fin (S i).length,
        T.determinantComplexPower (C.size (e a)) (v a.1) (C.leviProjection R q (e a)) := by
      symm
      apply Fintype.prod_equiv e
      intro a
      rw [e.symm_apply_apply]
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      let qi := refinedParabolicEval R D S i ⟨D.leviProjection R q', hinner⟩
      let χ := T.unramifiedCharacter
        (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (v i))
      change (∏ k, χ (determinant (C.leviProjection R q (e ⟨i, k⟩)))) =
        χ (determinant qi.val)
      rw [determinant_blockParabolic, map_prod]
      apply Finset.prod_congr rfl
      intro k _
      have hproj : (S i).leviProjection R qi k =
          reindex (finCongr (hs ⟨i, k⟩).symm) (C.leviProjection R q (e ⟨i, k⟩)) := by
        apply Units.ext
        apply Matrix.ext
        intro x y
        change q.val (D.index i ((S i).index k x)) (D.index i ((S i).index k y)) =
          q.val (C.index (e ⟨i, k⟩) (Fin.cast (hs ⟨i, k⟩) x))
            (C.index (e ⟨i, k⟩) (Fin.cast (hs ⟨i, k⟩) y))
        rw [hc, hc]
      rw [hproj, determinant_reindex]

/-- Pulling a shift back from a coarse shape along a consecutive block refinement
gives the same Iwasawa twist. -/
theorem iwasawaTwist_refinement (v : Fin D.length → ℂ) (g : GeneralLinear N F.Carrier) :
    iwasawaTwist T C (fun b => v (e.symm b).1) g = iwasawaTwist T D v g := by
  obtain ⟨gq, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T C g
  let q : C.parabolic F.Carrier := ⟨gq, hq⟩
  obtain ⟨q', hq', hv⟩ := parabolicTwist_refinement (T := T) S e hs hc v q
  change iwasawaTwist T C _ (q.val * k) = iwasawaTwist T D _ (q.val * k)
  rw [iwasawaTwist_mul _ q hk, ← hq', iwasawaTwist_mul _ q' hk]
  exact hv

end Refinement

private theorem iwasawaTwist_of_mem_unipotent {C : BlockShape N} (v : Fin C.length → ℂ)
    {g : GeneralLinear N F.Carrier} (hg : g ∈ C.unipotentSubgroup F.Carrier) :
    iwasawaTwist T C v g = 1 := by
  obtain ⟨q, hq, rfl⟩ := hg
  rw [show (C.parabolic F.Carrier).subtype q = q.val * 1 by simp, iwasawaTwist_mul v q (one_mem _)]
  have hdiag : C.leviProjection F.Carrier q = 1 := hq
  simp [parabolicTwist, hdiag]

section Adjacent

variable (B : BlockShape N) (j : ℕ) (hj : j + 1 < B.length)

local notation "Bₛ" => B.permute (B.adjacentSwap j hj)
local notation "Bₘ" => B.adjacentMerge j hj
local notation "σ" => B.adjacentSwap j hj

private theorem adjacentSwap_inv : σ⁻¹ = σ := Equiv.swap_inv _ _

private theorem adjacentCollapse_swap (b : Fin B.length) :
    B.adjacentCollapse j hj (σ b) = B.adjacentCollapse j hj b := by
  let l : Fin B.length := ⟨j, by omega⟩
  let r : Fin B.length := ⟨j + 1, hj⟩
  change B.adjacentCollapse j hj (Equiv.swap l r b) = B.adjacentCollapse j hj b
  by_cases hl : b = l
  · rw [hl, Equiv.swap_apply_left, B.adjacentCollapse_eq_iff]
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  by_cases hr : b = r
  · rw [hr, Equiv.swap_apply_right, B.adjacentCollapse_eq_iff]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  rw [Equiv.swap_apply_of_ne_of_ne hl hr]

private theorem blockIndex_adjacentMerge_swap (a : Fin N) :
    blockIndex Bₘ a = B.adjacentCollapse j hj (blockIndex Bₛ a) := by
  apply Fin.ext
  have h := congrArg (fun A : BlockShape N => (blockIndex A a).val)
    (B.adjacentMerge_permute_adjacentSwap j hj)
  change (blockIndex (BlockShape.adjacentMerge Bₛ j hj) a).val = (blockIndex Bₘ a).val at h
  rw [BlockShape.blockIndex_adjacentMerge Bₛ j hj a] at h
  exact h.symm

private theorem weylRepresentative_mem_adjacentMerge :
    weylRepresentative (F := F) B σ ∈ BlockShape.parabolic Bₘ F.Carrier := by
  rw [mem_parabolic_iff_blockIndex]
  intro a b hab
  rw [weylRepresentative, adjacentSwap_inv, titsLift, permutation_mul_entry]
  have ht : (B.blockPermutation σ).symm a ≠ b := by
    intro he
    have hperm : a = B.blockPermutation σ b := by
      simpa only [Equiv.apply_symm_apply] using congrArg (B.blockPermutation σ) he
    have hblock : blockIndex Bₘ a = blockIndex Bₘ b := by
      rw [hperm, blockIndex_adjacentMerge_swap, CuspidalSupport.blockIndex_blockPermutation,
        show (σ).symm = σ from adjacentSwap_inv B j hj, adjacentCollapse_swap,
        B.blockIndex_adjacentMerge]
    exact (ne_of_lt hab) hblock.symm
  change Matrix.diagonal (fun c => (-1 : F.Carrier) ^ titsExponent (B.blockPermutation σ) c)
    ((B.blockPermutation σ).symm a) b = 0
  exact Matrix.diagonal_apply_ne _ ht

/-- The shift on the merged shape, read from the first fine block in each coarse block. -/
def adjacentMergeParameter (u : Fin B.length → ℂ) (a : Fin (Bₘ).length) : ℂ :=
  u (B.adjacentBlockEquiv j hj ⟨a, ⟨0, by
    rw [B.adjacentRefinement_length]
    split_ifs <;> omega⟩⟩)

private theorem adjacentMergeParameter_pullback (u : Fin B.length → ℂ)
    (hu : u ⟨j, by omega⟩ = u ⟨j + 1, hj⟩) (b : Fin B.length) :
    adjacentMergeParameter B j hj u ((B.adjacentBlockEquiv j hj).symm b).1 = u b := by
  have hl : j < B.length := by omega
  have hconstant (b₁ b₂ : Fin B.length)
      (hb : B.adjacentCollapse j hj b₁ = B.adjacentCollapse j hj b₂) : u b₁ = u b₂ := by
    rcases (B.adjacentCollapse_eq_iff j hj b₁ b₂).mp hb with he | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [he]
    · rw [show b₁ = ⟨j, hl⟩ from Fin.ext h₁, show b₂ = ⟨j + 1, hj⟩ from Fin.ext h₂]
      exact hu
    · rw [show b₁ = ⟨j + 1, hj⟩ from Fin.ext h₁, show b₂ = ⟨j, hl⟩ from Fin.ext h₂]
      exact hu.symm
  rw [B.adjacentBlockEquiv_symm_fst]
  unfold adjacentMergeParameter
  exact hconstant _ _ (B.adjacentCollapse_adjacentBlockEquiv j hj _)

/-- A shift equal on the two exchanged blocks contributes no twist to the compact
arguments of the adjacent intertwining integral. -/
theorem iwasawaTwist_adjacent_integral (u : Fin B.length → ℂ)
    (hu : u ⟨j, by omega⟩ = u ⟨j + 1, hj⟩)
    (x : InversionCoordinates B σ → F.Carrier) (k : maximalCompact T N) :
    iwasawaTwist T B u
      ((weylRepresentative (F := F) B σ)⁻¹ * inversionRadical B σ x * k.val) = 1 := by
  let v := adjacentMergeParameter B j hj u
  have hparam : (fun b => v ((B.adjacentBlockEquiv j hj).symm b).1) = u :=
    funext (adjacentMergeParameter_pullback B j hj u hu)
  have hsource (g : GeneralLinear N F.Carrier) :
      iwasawaTwist T B u g = iwasawaTwist T Bₘ v g := by
    have h := iwasawaTwist_refinement (T := T) (C := B) (D := Bₘ)
      (B.adjacentRefinement j hj)
      (B.adjacentBlockEquiv j hj) (B.adjacentBlock_size j hj) (B.adjacent_index j hj) v g
    rwa [hparam] at h
  let r := inversionRadical B σ x
  have hrad : iwasawaTwist T Bₘ v r = 1 := by
    rw [← iwasawaTwist_refinement (T := T) (C := Bₛ) (D := Bₘ) (B.adjacentSwapRefinement j hj)
      (B.adjacentSwapBlockEquiv j hj) (B.adjacentSwapBlock_size j hj)
      (B.adjacentSwap_index j hj) v r]
    apply iwasawaTwist_of_mem_unipotent
    simpa only [permutedShape, adjacentSwap_inv] using inversionRadical_mem σ x
  let w := weylRepresentative (F := F) B σ
  let q : BlockShape.parabolic Bₘ F.Carrier :=
    ⟨w⁻¹, inv_mem (weylRepresentative_mem_adjacentMerge B j hj)⟩
  have hq : q.val ∈ maximalCompact T N :=
    inv_mem (weylRepresentative_mem_maximalCompact T B σ)
  rw [iwasawaTwist_mul_maximalCompact _ _ k.property, hsource]
  change iwasawaTwist T Bₘ v (q.val * r) = 1
  rw [iwasawaTwist_parabolic_mul, parabolicTwist_eq_one v q hq, hrad, mul_one]

end Adjacent

/-- Transport between parameters with equal adjacent differences preserves the values
of the input section used in the compact intertwining integral. -/
theorem inducedEval_extendParameter_adjacent_integral {B : BlockShape N} {i j : Fin B.length}
    (hij : j.val = i.val + 1) {π : Blocks.{uF, uV} T B} {s t : Fin B.length → ℂ}
    (hst : t i - t j = s i - s j) (f : induced T B π s)
    (x : InversionCoordinates B (Equiv.swap i j) → F.Carrier) (k : maximalCompact T N) :
    let g := (weylRepresentative (F := F) B (Equiv.swap i j))⁻¹ *
      inversionRadical B (Equiv.swap i j) x * k.val
    inducedEval (extendParameter f t) g = inducedEval f g := by
  rcases i with ⟨l, hl⟩
  rcases j with ⟨r, hr⟩
  change r = l + 1 at hij
  subst r
  have ht : t ⟨l, hl⟩ - s ⟨l, hl⟩ = t ⟨l + 1, hr⟩ - s ⟨l + 1, hr⟩ := by
    linear_combination hst
  let g := (weylRepresentative (F := F) B (B.adjacentSwap l hr))⁻¹ *
    inversionRadical B (B.adjacentSwap l hr) x * k.val
  change inducedEval (extendParameter f t) g = inducedEval f g
  have hg : iwasawaTwist T B (fun b => t b - s b) g = 1 :=
    iwasawaTwist_adjacent_integral B l hr (fun b => t b - s b) ht x k
  rw [inducedEval_extendParameter, hg, Units.val_one, one_smul]

end Langlands.NormalizedIntertwining
