import Langlands.Covering.KazhdanPatterson.CoveredEqualBlockWeyl
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Group.GL.UpperTriangularMaximalSolvable

/-! # The two Weyl cosets of the equal-block Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation transvectionUnit blockSum scalar)
open Geometric (blockIndex blockIndex_index)
open Shahidi
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {r : ℕ} (hr : 0 < r)

local notation "B" => (twoBlocks r r hr hr)
local notation "pW" => (blockWeylPermutation r r)
local notation "W" => (blockWeyl r r F)
local notation "Wsign" => (signedBlockWeyl r F)
local notation "flip" => (Equiv.swap (0 : Fin 2) 1)

private theorem blockIndex_blockWeylPermutation (x : Fin (r + r)) :
    blockIndex B (pW x) = flip (blockIndex B x) := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x
  · have he : pW (a.castAdd r) = a.natAdd r := by simpa using blockWeylPermutation_first r r a
    rw [he, ← twoBlocks_index_first hr hr a, ← twoBlocks_index_second hr hr a,
      blockIndex_index B 1 a, blockIndex_index B 0 a]
    exact (Equiv.swap_apply_left _ _).symm
  · have he : pW (a.natAdd r) = a.castAdd r := by simpa using blockWeylPermutation_second r r a
    rw [he, ← twoBlocks_index_first hr hr a, ← twoBlocks_index_second hr hr a,
      blockIndex_index B 0 a, blockIndex_index B 1 a]
    exact (Equiv.swap_apply_right _ _).symm

private theorem transvection_mem_levi_iff {a b : Fin (r + r)} (hab : a ≠ b) :
    transvectionUnit (F := F) a b hab 1 ∈ (B).leviSubgroup F ↔ blockIndex B a = blockIndex B b := by
  rw [mem_leviSubgroup_iff_blockIndex]
  constructor
  · intro h
    by_contra he
    have hz := h a b he
    change Matrix.transvection a b (1 : F) a b = 0 at hz
    simp [Matrix.transvection, hab] at hz
  · intro h x y hxy
    have hne : x ≠ y := fun he => hxy (congrArg (blockIndex B) he)
    have he : ¬ (a = x ∧ b = y) := fun ⟨ha, hb⟩ => hxy (ha ▸ hb ▸ h)
    change Matrix.transvection a b (1 : F) x y = 0
    simp [Matrix.transvection, Matrix.one_apply_ne hne, he]

private theorem permutation_mem_levi_of_blockIndex (p : Equiv.Perm (Fin (r + r)))
    (hp : ∀ a, blockIndex B (p a) = blockIndex B a) : permutation (r + r) F p ∈ (B).leviSubgroup F := by
  rw [mem_leviSubgroup_iff_blockIndex]
  intro x y hxy
  rw [GeneralLinear.permutation_entry, ite_eq_right_iff]
  intro he
  exact (hxy ((congrArg (blockIndex B) he).symm.trans (hp y))).elim

private theorem block_or_swap_of_permutation_normalizes (p : Equiv.Perm (Fin (r + r)))
    (hp : ∀ x ∈ (B).leviSubgroup F,
      permutation (r + r) F p * x * (permutation (r + r) F p)⁻¹ ∈ (B).leviSubgroup F) :
    permutation (r + r) F p ∈ (B).leviSubgroup F ∨
      W⁻¹ * permutation (r + r) F p ∈ (B).leviSubgroup F := by
  have hsame (a b : Fin (r + r)) (hab : blockIndex B a = blockIndex B b) :
      blockIndex B (p a) = blockIndex B (p b) := by
    rcases eq_or_ne a b with rfl | hne
    · rfl
    have hmem := hp _ ((transvection_mem_levi_iff hr (F := F) hne).mpr hab)
    rw [GeneralLinear.UpperTriangularMaximalSolvable.permutation_conjugate_transvection] at hmem
    exact (transvection_mem_levi_iff hr (F := F) (p.injective.ne hne)).mp hmem
  let a₀ (i : Fin 2) : Fin (r + r) := (B).index i ⟨0, (B).positive i⟩
  let q (i : Fin 2) := blockIndex B (p (a₀ i))
  have he (a : Fin (r + r)) : blockIndex B (p a) = q (blockIndex B a) :=
    hsame a (a₀ (blockIndex B a)) (blockIndex_index B _ _).symm
  have hsurj : Function.Surjective q := by
    intro i
    obtain ⟨a, ha⟩ := p.surjective (a₀ i)
    refine ⟨blockIndex B a, (he a).symm.trans ?_⟩
    rw [ha]
    exact blockIndex_index B i _
  have hinj : Function.Injective q := Finite.injective_iff_surjective.mpr hsurj
  have hne : q 0 ≠ q 1 := hinj.ne (by decide)
  by_cases h : q 0 = 0
  · have h' : q 1 = 1 := by
      rw [h] at hne
      apply Fin.ext
      show (q 1).val = 1
      have h2 : (q 1).val < 2 := (q 1).isLt
      have hh : (q 1).val ≠ 0 := fun hh => hne (Fin.ext hh).symm
      omega
    have hsame' (i : Fin 2) : q i = i := by fin_cases i <;> assumption
    exact Or.inl (permutation_mem_levi_of_blockIndex hr p fun a => (he a).trans (hsame' _))
  · have h₀ : q 0 = 1 := by
      apply Fin.ext
      show (q 0).val = 1
      have h2 : (q 0).val < 2 := (q 0).isLt
      have hh : (q 0).val ≠ 0 := fun hh => h (Fin.ext hh)
      omega
    have h₁ : q 1 = 0 := by
      rw [h₀] at hne
      apply Fin.ext
      show (q 1).val = 0
      have h2 : (q 1).val < 2 := (q 1).isLt
      have hh : (q 1).val ≠ 1 := fun hh => hne (Fin.ext hh).symm
      omega
    have hswap (i : Fin 2) : q i = flip i := by
      fin_cases i
      · exact h₀.trans (Equiv.swap_apply_left _ _).symm
      · exact h₁.trans (Equiv.swap_apply_right _ _).symm
    apply Or.inr
    rw [blockWeyl, ← map_inv, ← map_mul]
    apply permutation_mem_levi_of_blockIndex hr
    intro a
    apply (flip).injective
    have ht := blockIndex_blockWeylPermutation hr ((pW).symm (p a))
    rw [(pW).apply_symm_apply, he, hswap] at ht
    exact ht.symm

private theorem signInverse_mul_permutation_mem_levi : Wsign⁻¹ * W ∈ (B).leviSubgroup F := by
  let s := blockSum (n := r) (m := r) (scalar (n := r) (-1 : Fˣ), 1)
  let t := blockSum (n := r) (m := r) (1, scalar (n := r) (-1 : Fˣ))
  have hS : Wsign = s * W := signedBlockWeyl_eq_sign_mul_blockWeyl (r := r) (R := F)
  have ht : Wsign * t * Wsign⁻¹ = s := signedBlockWeyl_conjugate_blockSum (r := r) (R := F) _ _
  have he : Wsign⁻¹ * W = t⁻¹ := by
    have hx : W = s⁻¹ * Wsign := by rw [hS, inv_mul_cancel_left]
    rw [hx, ← ht]
    group
  rw [he]
  apply ((B).leviSubgroup F).inv_mem
  exact ⟨(twoBlockLeviEquiv hr hr F).symm (1, scalar (-1 : Fˣ)), by rw [twoBlocks_leviEmbedding]; rfl⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)

/-- A permutation lift normalizing the equal-block Levi lies in one of the two
cosets represented by `1` and the lifted signed block swap. -/
theorem kpPermutationLift_mem_levi_or_signedWeyl_coset (g : σ.Extension)
    (hp : ∃ p : Equiv.Perm (Fin (r + r)), projection σ g = permutation (r + r) F p)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ) :
    g ∈ leviPreimage B σ ∨ (kpSignedBlockWeyl σ hn hr)⁻¹ * g ∈ leviPreimage B σ := by
  obtain ⟨p, hp⟩ := hp
  have hpres (x : GeneralLinear (r + r) F) (hx : x ∈ (B).leviSubgroup F) :
      permutation (r + r) F p * x * (permutation (r + r) F p)⁻¹ ∈ (B).leviSubgroup F := by
    obtain ⟨y, hy⟩ := projection_surjective σ x
    have hy' : y ∈ leviPreimage B σ := by
      change projection σ y ∈ (B).leviSubgroup F
      rw [hy]
      exact hx
    have hc : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    have hh := (hg (g * y * g⁻¹)).mpr (by rw [hc]; exact hy')
    change projection σ (g * y * g⁻¹) ∈ (B).leviSubgroup F at hh
    simpa only [map_mul, map_inv, hp, hy] using hh
  rcases block_or_swap_of_permutation_normalizes hr p hpres with h | h
  · exact Or.inl (by change projection σ g ∈ (B).leviSubgroup F; rw [hp]; exact h)
  · apply Or.inr
    change projection σ ((kpSignedBlockWeyl σ hn hr)⁻¹ * g) ∈ (B).leviSubgroup F
    rw [map_mul, map_inv, projection_kpSignedBlockWeyl, hp]
    have he : Wsign⁻¹ * permutation (r + r) F p =
        (Wsign⁻¹ * W) * (W⁻¹ * permutation (r + r) F p) := by group
    rw [he]
    exact ((B).leviSubgroup F).mul_mem (signInverse_mul_permutation_mem_levi hr) h

end Langlands.KazhdanPatterson
