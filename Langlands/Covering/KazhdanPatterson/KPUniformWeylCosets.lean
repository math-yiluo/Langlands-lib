import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Representation.CuspidalSupport.BlockPermutation
import Langlands.Representation.CuspidalSupport.TotalConjugatingCountProof
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.Aubert.LengthMinimality

/-! # Weyl transporters of a uniform covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open CuspidalSupport Geometric
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- The canonical lift of a block reordering of the uniform Levi. The label `e i` moves to
position `i`. -/
def kpUniformPermutationLift (e : Equiv.Perm (Fin m)) : σ.Extension :=
  kpPermutationLift σ ((B).blockPermutation e)

@[simp]
theorem projection_kpUniformPermutationLift (e : Equiv.Perm (Fin m)) :
    projection σ (kpUniformPermutationLift hd σ e) = permutation (m * d) F ((B).blockPermutation e) :=
  projection_kpPermutationLift σ _

private theorem uniform_blockIndex_permutation (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B ((B).blockPermutation e x) = e.symm (blockIndex B x) :=
  blockIndex_blockPermutation B e x

private theorem uniform_blockIndex_permutation_symm (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B (((B).blockPermutation e).symm x) = e (blockIndex B x) := by
  have h := uniform_blockIndex_permutation hd e (((B).blockPermutation e).symm x)
  have h' : blockIndex B x = e.symm (blockIndex B (((B).blockPermutation e).symm x)) := by
    simpa only [Equiv.apply_symm_apply] using h
  exact ((congrArg e h').trans (e.apply_symm_apply _)).symm

/-- The lifted block reordering normalizes the uniform covered Levi. -/
theorem kpUniformPermutationLift_normalizes (e : Equiv.Perm (Fin m)) (x : σ.Extension) :
    x ∈ leviPreimage B σ ↔
      (kpUniformPermutationLift hd σ e)⁻¹ * x * kpUniformPermutationLift hd σ e ∈ leviPreimage B σ := by
  let w := (B).blockPermutation e
  have hw : ConjugatesLevi (F := F) B B w := conjugatesLevi_blockPermutation B e
  unfold ConjugatesLevi at hw
  change projection σ x ∈ (B).leviSubgroup F ↔ projection σ (_ * x * _) ∈ (B).leviSubgroup F
  rw [map_mul, map_mul, map_inv, projection_kpUniformPermutationLift]
  conv_lhs => rw [← hw]
  simpa only [MulAut.conj_symm_apply] using (Subgroup.mem_map_equiv
    (f := MulAut.conj (permutation (m * d) F w)) (K := (B).leviSubgroup F) (x := projection σ x))

/-- The block-permutation representative lies in the Levi exactly when it fixes every block. -/
theorem kpUniformPermutationLift_mem_iff (e : Equiv.Perm (Fin m)) :
    kpUniformPermutationLift hd σ e ∈ leviPreimage B σ ↔ e = 1 := by
  change projection σ (kpUniformPermutationLift hd σ e) ∈ (B).leviSubgroup F ↔ _
  rw [projection_kpUniformPermutationLift, permutation_mem_levi_iff]
  constructor
  · intro h
    apply Equiv.ext
    intro j
    let a := (B).index (e j) ⟨0, hd⟩
    have ha : blockIndex B a = e j := blockIndex_index B _ _
    have hb := (uniform_blockIndex_permutation hd e a).symm.trans (h a)
    rw [ha, Equiv.symm_apply_apply] at hb
    exact hb.symm
  · rintro rfl a
    exact blockIndex_blockPermutation B 1 a

/-- Distinct block labels parameterize distinct cosets of the actual covered Levi. -/
theorem kpUniformPermutationLift_inv_mul_mem_iff (e f : Equiv.Perm (Fin m)) :
    (kpUniformPermutationLift hd σ e)⁻¹ * kpUniformPermutationLift hd σ f ∈ leviPreimage B σ ↔ e = f := by
  change projection σ ((kpUniformPermutationLift hd σ e)⁻¹ * kpUniformPermutationLift hd σ f) ∈
    (B).leviSubgroup F ↔ _
  rw [map_mul, map_inv, projection_kpUniformPermutationLift, projection_kpUniformPermutationLift,
    ← map_inv, ← map_mul, permutation_mem_levi_iff]
  constructor
  · intro h
    apply Equiv.ext
    intro j
    let a := (B).index (f j) ⟨0, hd⟩
    have hb := h a
    change blockIndex B (((B).blockPermutation e).symm ((B).blockPermutation f a)) = blockIndex B a at hb
    have ha : blockIndex B a = f j := blockIndex_index B _ _
    rw [uniform_blockIndex_permutation_symm, uniform_blockIndex_permutation,
      ha, Equiv.symm_apply_apply] at hb
    exact hb
  · rintro rfl a
    rw [inv_mul_cancel]
    rfl

/-- Every permutation lift normalizing the uniform Levi has a canonical block representative
modulo that Levi. -/
theorem exists_kpUniformPermutationLift_inv_mul_mem (g : σ.Extension)
    (hw : KPWeylAssociate σ I I g)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    ∃ e : Equiv.Perm (Fin m), g⁻¹ * kpUniformPermutationLift hd σ e ∈ kpStandardLevi σ I := by
  obtain ⟨w, hw⟩ := hw
  have hshape : kpRootShape (m * d) I = B := kpRootShape_leviRootSubsetEquiv _ _
  have hL : kpStandardLevi σ I = leviPreimage B σ := by rw [kpStandardLevi, hshape]
  have hw' : ConjugatesLevi (F := F) B B w := by
    unfold ConjugatesLevi
    ext x
    rw [Subgroup.mem_map_equiv]
    change (permutation (m * d) F w)⁻¹ * x * permutation (m * d) F w ∈ (B).leviSubgroup F ↔
      x ∈ (B).leviSubgroup F
    obtain ⟨y, rfl⟩ := projection_surjective σ x
    have hy := hg y
    rw [hL] at hy
    change projection σ y ∈ (B).leviSubgroup F ↔ projection σ (g⁻¹ * y * g) ∈ (B).leviSubgroup F at hy
    rw [map_mul, map_mul, map_inv, hw] at hy
    exact hy.symm
  let b : Equiv.Perm (Fin m) :=
    Equiv.ofBijective (blockMap B B w) (TotalConjugatingCount.blockMap_bijective hw')
  refine ⟨b.symm, ?_⟩
  rw [hL]
  change projection σ (g⁻¹ * kpUniformPermutationLift hd σ b.symm) ∈ (B).leviSubgroup F
  rw [map_mul, map_inv, hw, projection_kpUniformPermutationLift, ← map_inv, ← map_mul,
    permutation_mem_levi_iff]
  intro x
  change blockIndex B (w.symm ((B).blockPermutation b.symm x)) = blockIndex B x
  apply b.injective
  change blockMap B B w (blockIndex B (w.symm ((B).blockPermutation b.symm x))) =
    b (blockIndex B x)
  rw [← TotalConjugatingCount.blockIndex_apply hw', w.apply_symm_apply]
  exact blockIndex_blockPermutation B b.symm x

section Adjacent

variable {k : ℕ} (hk : k + 1 < m)

local notation "C" => BlockShape.adjacentMerge B k hk
local notation "J" => BlockShape.leviRootSubsetEquiv (m * d) C
local notation "collapse" => BlockShape.adjacentCollapse B k hk
local notation "Swap" => BlockShape.adjacentSwap B k hk

private theorem uniform_blockIndex_adjacentMerge (x : Fin (m * d)) :
    blockIndex C x = collapse (blockIndex B x) :=
  (B).blockIndex_adjacentMerge k hk x

/-- The root set of the uniform Levi is contained in the root set of the adjacent merge. -/
theorem kpUniform_roots_subset_adjacentMerge : I ⊆ J := by
  have he : (C).cuts ⊆ (B).cuts := by
    intro j hj
    rw [← Aubert.Support.adjacent_blockIndex_ne_iff_cut] at hj ⊢
    rw [uniform_blockIndex_adjacentMerge, uniform_blockIndex_adjacentMerge] at hj
    exact fun h => hj (congrArg collapse h)
  apply Finset.compl_subset_compl.mp
  rw [← kpRootShape_cuts (m * d) J, ← kpRootShape_cuts (m * d) I,
    kpRootShape_leviRootSubsetEquiv, kpRootShape_leviRootSubsetEquiv]
  exact he

private theorem collapse_permutation_eq (e : Equiv.Perm (Fin m))
    (he : ∀ i, collapse (e i) = collapse i) : e = 1 ∨ e = Swap := by
  let a : Fin m := ⟨k, by omega⟩
  let b : Fin m := ⟨k + 1, hk⟩
  have hab : a ≠ b := by
    intro h
    have hv : k = k + 1 := congrArg Fin.val h
    omega
  have hfixed (i : Fin m) (hia : i ≠ a) (hib : i ≠ b) : e i = i := by
    rcases ((B).adjacentCollapse_eq_iff k hk (e i) i).mp (he i) with h | h | h
    · exact h
    · exact (hib (Fin.ext h.2)).elim
    · exact (hia (Fin.ext h.2)).elim
  have ha : e a = a ∨ e a = b := by
    rcases ((B).adjacentCollapse_eq_iff k hk (e a) a).mp (he a) with h | h | h
    · exact Or.inl h
    · have h' : k = k + 1 := h.2
      omega
    · exact Or.inr (Fin.ext h.1)
  have hb : e b = a ∨ e b = b := by
    rcases ((B).adjacentCollapse_eq_iff k hk (e b) b).mp (he b) with h | h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h.1)
    · have h' : k + 1 = k := h.2
      omega
  rcases ha with ha | ha
  · left
    have hb' := hb.resolve_left (fun h => hab (e.injective (ha.trans h.symm)))
    apply Equiv.ext
    intro i
    by_cases hia : i = a
    · subst i
      exact ha
    · by_cases hib : i = b
      · subst i
        exact hb'
      · exact hfixed i hia hib
  · right
    have hb' := hb.resolve_right (fun h => hab (e.injective (ha.trans h.symm)))
    apply Equiv.ext
    intro i
    change e i = Equiv.swap a b i
    by_cases hia : i = a
    · subst i
      rw [Equiv.swap_apply_left, ha]
    · by_cases hib : i = b
      · subst i
        rw [Equiv.swap_apply_right, hb']
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, hfixed i hia hib]

/-- A reordering lift lies in the Levi with two adjacent blocks merged exactly for the identity
and the transposition of those two blocks. -/
theorem kpUniformPermutationLift_mem_adjacentMerge_iff (e : Equiv.Perm (Fin m)) :
    kpUniformPermutationLift hd σ e ∈ kpStandardLevi σ J ↔ e = 1 ∨ e = Swap := by
  rw [mem_kpStandardLevi, kpRootShape_leviRootSubsetEquiv, projection_kpUniformPermutationLift,
    permutation_mem_levi_iff]
  constructor
  · intro h
    apply collapse_permutation_eq hd hk e
    intro i
    let a := (B).index (e i) ⟨0, hd⟩
    have ha : blockIndex B a = e i := blockIndex_index B _ _
    have hx := h a
    change blockIndex C ((B).blockPermutation e a) = blockIndex C a at hx
    rw [uniform_blockIndex_adjacentMerge, uniform_blockIndex_adjacentMerge,
      uniform_blockIndex_permutation, ha, Equiv.symm_apply_apply] at hx
    exact hx.symm
  · intro he a
    change blockIndex C ((B).blockPermutation e a) = blockIndex C a
    rw [uniform_blockIndex_adjacentMerge, uniform_blockIndex_adjacentMerge, uniform_blockIndex_permutation]
    rcases he with rfl | rfl
    · rfl
    · let i : Fin m := blockIndex B a
      let a₀ : Fin m := ⟨k, by omega⟩
      let b₀ : Fin m := ⟨k + 1, hk⟩
      let f : Fin m → Fin (C).length := collapse
      change f (Equiv.swap a₀ b₀ i) = f i
      have hba : f b₀ = f a₀ :=
        ((B).adjacentCollapse_eq_iff k hk b₀ a₀).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      by_cases hia : i = a₀
      · have hi : Equiv.swap a₀ b₀ i = b₀ :=
          (congrArg (Equiv.swap a₀ b₀) hia).trans (Equiv.swap_apply_left _ _)
        exact (congrArg f hi).trans (hba.trans (congrArg f hia.symm))
      · by_cases hib : i = b₀
        · have hi : Equiv.swap a₀ b₀ i = a₀ :=
            (congrArg (Equiv.swap a₀ b₀) hib).trans (Equiv.swap_apply_right _ _)
          exact (congrArg f hi).trans (hba.symm.trans (congrArg f hib.symm))
        · exact congrArg f (Equiv.swap_apply_of_ne_of_ne hia hib)

/-- The uniform self-Jacquet calculation inside an adjacent merge has two Weyl cosets. -/
theorem kpUniform_adjacentMerge_two_cosets (g : σ.Extension) (hgJ : g ∈ kpStandardLevi σ J)
    (hw : KPWeylAssociate σ I I g)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    g ∈ kpStandardLevi σ I ∨
      g⁻¹ * kpUniformPermutationLift hd σ Swap ∈ kpStandardLevi σ I := by
  obtain ⟨e, he⟩ := exists_kpUniformPermutationLift_inv_mul_mem hd σ g hw hg
  have heJ : kpUniformPermutationLift hd σ e ∈ kpStandardLevi σ J := by
    have h := (kpStandardLevi σ J).mul_mem hgJ
      (kpStandardLevi_mono σ (kpUniform_roots_subset_adjacentMerge hd hk) he)
    simpa only [mul_inv_cancel_left] using h
  rcases (kpUniformPermutationLift_mem_adjacentMerge_iff hd σ hk e).mp heJ with rfl | rfl
  · left
    have h1 : kpUniformPermutationLift hd σ 1 ∈ kpStandardLevi σ I := by
      rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
      exact (kpUniformPermutationLift_mem_iff hd σ 1).mpr rfl
    have hm := (kpStandardLevi σ I).mul_mem h1 ((kpStandardLevi σ I).inv_mem he)
    simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using hm
  · exact Or.inr he

end Adjacent

end Langlands.KazhdanPatterson
