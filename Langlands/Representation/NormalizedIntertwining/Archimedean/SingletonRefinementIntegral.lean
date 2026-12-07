import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentGeometry
import Langlands.Representation.NormalizedIntertwining.CocycleWeyl

/-!
# Refining the archimedean intertwining integral to singleton blocks

The coordinate permutation of a block permutation gives an integral on the
singleton refinement. Both integrals use the same Tits representative and the
same entries of the upper unipotent radical, with the same product measures.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean MeasureTheory
open BlockShape Geometric

variable {n : ℕ} (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))

private def inversionEntry (d : InversionCoordinates B σ) :
    InversionRoot (coordinatePerm B σ) :=
  let C := permutedShape B σ
  ⟨(C.index d.1.1.1.1 d.2.1, C.index d.1.1.1.2 d.2.2), by
    rw [isInversionRoot_coordinatePerm_iff, blockIndex_index, blockIndex_index]
    exact ⟨d.1.1.2, d.1.2⟩⟩

/-- Inversion coordinates of a block permutation are the entries at the
inversion roots of its coordinate permutation. -/
def inversionEntryEquiv : InversionCoordinates B σ ≃ InversionRoot (coordinatePerm B σ) :=
  Equiv.ofBijective (inversionEntry B σ) (by
    let C := permutedShape B σ
    constructor
    · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, h⟩, ⟨a, b⟩⟩ ⟨⟨⟨⟨k, l⟩, hkl⟩, h'⟩, ⟨c, d⟩⟩ he
      have ha : (⟨i, a⟩ : C.Index) = ⟨k, c⟩ :=
        C.indexEquiv.injective (congrArg (fun r => r.val.1) he)
      have hb : (⟨j, b⟩ : C.Index) = ⟨l, d⟩ :=
        C.indexEquiv.injective (congrArg (fun r => r.val.2) he)
      obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp ha
      obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.mp hb
      cases eq_of_heq ha
      cases eq_of_heq hb
      rfl
    · rintro ⟨⟨i, j⟩, h⟩
      obtain ⟨⟨k, a⟩, rfl⟩ := C.indexEquiv.surjective i
      obtain ⟨⟨l, b⟩, rfl⟩ := C.indexEquiv.surjective j
      rw [isInversionRoot_coordinatePerm_iff,
        show C.indexEquiv ⟨k, a⟩ = C.index k a from rfl,
        show C.indexEquiv ⟨l, b⟩ = C.index l b from rfl,
        blockIndex_index, blockIndex_index] at h
      exact ⟨⟨⟨⟨(k, l), h.1⟩, h.2⟩, (a, b)⟩, rfl⟩)

variable {F : Type} [RCLike F]

/-- The block inversion radical is the same matrix as the inversion radical
indexed by the roots of the coordinate permutation. -/
theorem inversionRadical_entries (X : InversionRoot (coordinatePerm B σ) → F) :
    inversionRadical F B σ (X ∘ inversionEntryEquiv B σ) =
      ((inversionCoordinates (coordinatePerm B σ)).symm X).val := by
  let C := permutedShape B σ
  apply Units.ext
  ext i j
  obtain ⟨⟨k, a⟩, rfl⟩ := C.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := C.indexEquiv.surjective j
  change inversionRadical F B σ (X ∘ inversionEntryEquiv B σ) (C.index k a) (C.index l b) = _
  rw [inversionCoordinates_symm_entry]
  have hr : IsInversionRoot (coordinatePerm B σ) (C.indexEquiv ⟨k, a⟩, C.indexEquiv ⟨l, b⟩) ↔
      k < l ∧ σ⁻¹ l < σ⁻¹ k := by
    change IsInversionRoot (coordinatePerm B σ) (C.index k a, C.index l b) ↔ _
    rw [isInversionRoot_coordinatePerm_iff, blockIndex_index, blockIndex_index]
    rfl
  let Y : C.RadicalCoordinates F := fun ij d e =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then (X ∘ inversionEntryEquiv B σ) ⟨⟨ij, h⟩, (d, e)⟩ else 0
  change C.radicalMatrix F Y (C.index k a) (C.index l b) = _
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [C.radicalMatrix_apply_upper F Y hkl]
    dsimp only [Y]
    by_cases hσ : σ⁻¹ l < σ⁻¹ k
    · rw [dite_eq_left hσ, dite_eq_left (hr.mpr ⟨hkl, hσ⟩)]
      rfl
    · have hne : C.indexEquiv ⟨k, a⟩ ≠ C.indexEquiv ⟨l, b⟩ :=
        (C.index_lt_index_of_block_lt hkl a b).ne
      rw [dite_eq_right hσ, dite_eq_right (fun h => hσ (hr.mp h).2), ite_eq_right hne]
  · rw [BlockShape.radicalMatrix_apply_same,
      dite_eq_right (fun h => (lt_irrefl k) (hr.mp h).1)]
    by_cases hab : a = b
    · subst b
      simp
    · have hne : C.indexEquiv ⟨k, a⟩ ≠ C.indexEquiv ⟨k, b⟩ :=
        fun h => hab ((C.index k).injective h)
      simp only [ite_eq_right hab, ite_eq_right hne]
  · have hne : C.indexEquiv ⟨k, a⟩ ≠ C.indexEquiv ⟨l, b⟩ :=
      (C.index_lt_index_of_block_lt hlk b a).ne'
    rw [BlockShape.radicalMatrix_apply_lower C F Y hlk,
      dite_eq_right (fun h => (not_lt_of_gt hlk) (hr.mp h).1), ite_eq_right hne]

@[simp] theorem coordinatePerm_singletons (w : Equiv.Perm (Fin n)) :
    coordinatePerm (singletons n) w = w := by
  have h (k : Fin n) : blockIndex (singletons n) k = k := by
    calc
      _ = blockIndex (singletons n) ((singletons n).index k (0 : Fin 1)) :=
        congrArg (blockIndex (singletons n)) (singletons_index k 0).symm
      _ = _ := blockIndex_index (singletons n) k 0
  have h' (k : Fin n) : blockIndex (permutedShape (singletons n) w) k = k := h k
  apply Equiv.ext
  intro k
  have heq := blockIndex_coordinatePerm (singletons n) w k
  rw [h', h] at heq
  exact heq

/-- The coordinate bijection from a block permutation to its singleton
refinement is obtained by identifying both with the same inversion roots. -/
def singletonRefinementInversionEquiv :
    InversionCoordinates B σ ≃ InversionCoordinates (singletons n) (coordinatePerm B σ) :=
  (inversionEntryEquiv B σ).trans
    (((inversionEntryEquiv (singletons n) (coordinatePerm B σ)).trans
      (Equiv.cast (congrArg InversionRoot (coordinatePerm_singletons (coordinatePerm B σ))))).symm)

/-- Reindexing by the singleton refinement leaves the inversion radical unchanged. -/
theorem inversionRadical_singletonRefinement
    (x : InversionCoordinates (singletons n) (coordinatePerm B σ) → F) :
    inversionRadical F B σ (x ∘ singletonRefinementInversionEquiv B σ) =
      inversionRadical F (singletons n) (coordinatePerm B σ) x := by
  let w := coordinatePerm B σ
  let e := inversionEntryEquiv (singletons n) w
  let X := x ∘ e.symm
  have hx : X ∘ e = x := funext fun r => congrArg x (e.symm_apply_apply r)
  have h (v : Equiv.Perm (Fin n)) (hv : coordinatePerm (singletons n) w = v)
      (Y : InversionRoot (coordinatePerm (singletons n) w) → F) :
      ((inversionCoordinates (F := F) (coordinatePerm (singletons n) w)).symm Y).val =
        ((inversionCoordinates v).symm
          (Y ∘ (Equiv.cast (congrArg InversionRoot hv)).symm)).val := by
    subst v
    rfl
  have he : x ∘ singletonRefinementInversionEquiv B σ =
      (X ∘ (Equiv.cast (congrArg InversionRoot (coordinatePerm_singletons w))).symm) ∘
        inversionEntryEquiv B σ := rfl
  calc
    _ = ((inversionCoordinates w).symm
        (X ∘ (Equiv.cast (congrArg InversionRoot (coordinatePerm_singletons w))).symm)).val := by
      rw [he, inversionRadical_entries]
    _ = ((inversionCoordinates (coordinatePerm (singletons n) w)).symm X).val :=
      (h w (coordinatePerm_singletons w) X).symm
    _ = _ := by rw [← inversionRadical_entries, hx]

/-- The coarse and refined standard integrands have the same integrability
and integral under the respective products of a scalar measure. -/
theorem singletonRefinement_integral [MeasurableSpace F] (μ : Measure F) [SigmaFinite μ]
    (f : Langlands.GeneralLinear n F → ℂ) (g : Langlands.GeneralLinear n F) :
    let w := coordinatePerm B σ
    let coarse (x : InversionCoordinates B σ → F) :=
      f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
    let refined (x : InversionCoordinates (singletons n) w → F) :=
      f ((weylRepresentative F (singletons n) w)⁻¹ *
        inversionRadical F (singletons n) w x * g)
    (Integrable coarse (Measure.pi fun _ => μ) ↔ Integrable refined (Measure.pi fun _ => μ)) ∧
      (∫ x, coarse x ∂(Measure.pi fun _ => μ)) = ∫ x, refined x ∂(Measure.pi fun _ => μ) := by
  intro w coarse refined
  let e := singletonRefinementInversionEquiv B σ
  let E := MeasurableEquiv.piCongrLeft (fun _ => F) e
  have hE : MeasurePreserving E (Measure.pi fun _ : InversionCoordinates B σ => μ)
      (Measure.pi fun _ : InversionCoordinates (singletons n) w => μ) :=
    measurePreserving_piCongrLeft (fun _ => μ) e
  have happ (x : InversionCoordinates B σ → F) : E x ∘ e = x := by
    funext j
    exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => F) x j
  have hcomp : refined ∘ E = coarse := by
    funext x
    change f ((weylRepresentative F (singletons n) w)⁻¹ *
      inversionRadical F (singletons n) w (E x) * g) =
        f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
    rw [weylRepresentative_singletonPermutation, ← inversionRadical_singletonRefinement, happ]
  exact ⟨hcomp ▸ hE.integrable_comp_emb E.measurableEmbedding,
    hcomp ▸ hE.integral_comp' refined⟩

/-- An inversion in the singleton refinement crosses two inverted coarse blocks. -/
theorem mem_singletonRefinement_inversions (a b : Fin n) :
    (a, b) ∈ permutationInversions n (coordinatePerm B σ) ↔
      (blockIndex B a, blockIndex B b) ∈ permutationInversions B.length σ := by
  rw [mem_permutationInversions_iff, mem_permutationInversions_iff]
  constructor
  · intro ⟨hab, hσ⟩
    have hr := (mem_reversedPairs_coordinatePerm_iff B σ a b).mp
      ((mem_reversedPairs_of_lt hab).mpr hσ)
    have hlt := lt_of_le_of_ne (blockIndex_monotone B hab.le) (mem_reversedPairs.mp hr).1
    exact ⟨hlt, (mem_reversedPairs_of_lt hlt).mp hr⟩
  · intro ⟨hab, hσ⟩
    have hlt := (coordinate_lt_iff_of_blockIndex_ne B hab.ne).mpr hab
    exact ⟨hlt, (mem_reversedPairs_of_lt hlt).mp
      ((mem_reversedPairs_coordinatePerm_iff B σ a b).mpr
        ((mem_reversedPairs_of_lt hab).mpr hσ))⟩

/-- Every inversion of the singleton refinement of an adjacent block swap
is a crossing from a coordinate of the first block to one of the second. -/
theorem prod_singletonRefinement_adjacentSwap {i j : Fin B.length}
    (hij : (j : ℕ) = (i : ℕ) + 1) {M : Type*} [CommMonoid M] (u : Fin n → Fin n → M) :
    (∏ p ∈ permutationInversions n (coordinatePerm B (Equiv.swap i j)), u p.1 p.2) =
      ∏ a : Fin (B.size i), ∏ b : Fin (B.size j), u (B.index i a) (B.index j b) := by
  let w := coordinatePerm B (Equiv.swap i j)
  let inversions := permutationInversions n w
  have hcross (a b : Fin n) : (a, b) ∈ inversions ↔ blockIndex B a = i ∧ blockIndex B b = j := by
    rw [mem_singletonRefinement_inversions, mem_permutationInversions_iff]
    exact adjacent_swap_inverts_iff hij _ _
  let e (p : Fin (B.size i) × Fin (B.size j)) : ↥inversions :=
    ⟨(B.index i p.1, B.index j p.2), (hcross _ _).mpr ⟨blockIndex_index B i p.1,
      blockIndex_index B j p.2⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro p q hpq
      exact Prod.ext ((B.index i).injective (congrArg (fun r : ↥inversions => r.val.1) hpq))
        ((B.index j).injective (congrArg (fun r : ↥inversions => r.val.2) hpq))
    · rintro ⟨⟨a, b⟩, hab⟩
      obtain ⟨⟨k, a'⟩, rfl⟩ := B.indexEquiv.surjective a
      obtain ⟨⟨l, b'⟩, rfl⟩ := B.indexEquiv.surjective b
      obtain ⟨hk, hl⟩ : k = i ∧ l = j := by
        have h := (hcross _ _).mp hab
        change blockIndex B (B.index k a') = i ∧ blockIndex B (B.index l b') = j at h
        simpa only [blockIndex_index] using h
      subst k l
      exact ⟨(a', b'), rfl⟩
  calc
    _ = ∏ p : ↥inversions, u p.val.1 p.val.2 := (Finset.prod_coe_sort inversions _).symm
    _ = ∏ p : Fin (B.size i) × Fin (B.size j), u (B.index i p.1) (B.index j p.2) :=
      (Fintype.prod_bijective e he _ _ fun _ => rfl).symm
    _ = _ := Fintype.prod_prod_type' (fun a b => u (B.index i a) (B.index j b))

end Langlands.NormalizedIntertwining.Archimedean
