import Langlands.AllFieldBZ.Group.GL.BlockIwahoriDefinitions
import Langlands.Group.GL.PrincipalBlockElimination

/-!
# All-field port of `Langlands.Group.GL.PrincipalBlockFactorizationProof`

Mechanical port of the field-dependent declarations of the p-adic module
`Langlands.Group.GL.PrincipalBlockFactorizationProof` to an arbitrary nonarchimedean local field
(`Langlands.AllFieldBZ.LocalFieldPackage`). See the paired Markdown.
-/
noncomputable section
open Matrix
namespace Langlands.AllFieldBZ.GeneralLinear.BlockShape
open Langlands.GeneralLinear.BlockShape
universe u v w t

section Blocks
variable {n : ℕ} (B : GeneralLinear.BlockShape n) (R : Type v) [CommRing R]

private theorem _root_.Langlands.GeneralLinear.BlockShape.indexEquiv_symm_index (i : Fin B.length) (r : Fin (B.size i)) :
    B.indexEquiv.symm (B.index i r) = ⟨i, r⟩ :=
  B.indexEquiv.symm_apply_apply ⟨i, r⟩

private theorem _root_.Langlands.GeneralLinear.BlockShape.index_ne {i j : Fin B.length} (r : Fin (B.size i)) (s : Fin (B.size j))
    (hij : i ≠ j) : B.index i r ≠ B.index j s := by
  intro h
  have h' : B.indexEquiv ⟨i, r⟩ = B.indexEquiv ⟨j, s⟩ := h
  exact hij (congrArg Sigma.fst (B.indexEquiv.injective h'))

private theorem _root_.Langlands.GeneralLinear.BlockShape.one_index_ne {i j : Fin B.length} (r : Fin (B.size i))
    (s : Fin (B.size j)) (hij : i ≠ j) :
    (1 : GeneralLinear n R) (B.index i r) (B.index j s) = 0 := by
  change (1 : Matrix (Fin n) (Fin n) R) (B.index i r) (B.index j s) = 0
  exact one_apply_ne (B.index_ne r s hij)

private theorem _root_.Langlands.GeneralLinear.BlockShape.one_index_same (i : Fin B.length) (r s : Fin (B.size i)) :
    (1 : GeneralLinear n R) (B.index i r) (B.index i s) = if r = s then 1 else 0 := by
  change (1 : Matrix (Fin n) (Fin n) R) (B.index i r) (B.index i s) = _
  simp only [one_apply, (B.index i).injective.eq_iff]

/-- Two matrices agreeing on every pair of block coordinates are equal. -/
private theorem _root_.Langlands.GeneralLinear.BlockShape.ext_index {g h : GeneralLinear n R}
    (H : ∀ (i j : Fin B.length) (r : Fin (B.size i)) (s : Fin (B.size j)),
      g (B.index i r) (B.index j s) = h (B.index i r) (B.index j s)) : g = h := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective y
  exact H i j r s

/-- The opposite radical meets the upper parabolic trivially. -/
private theorem _root_.Langlands.GeneralLinear.BlockShape.eq_one_of_mem_opposite_of_mem_parabolic {g : GeneralLinear n R}
    (hl : g ∈ B.oppositeUnipotentSubgroup R) (hp : g ∈ B.parabolic R) : g = 1 := by
  rw [mem_oppositeUnipotentSubgroup_iff, mem_oppositeParabolic_iff] at hl
  rw [mem_parabolic_iff] at hp
  apply B.ext_index R
  intro i j r s
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hl.1 i j r s hij, B.one_index_ne R r s hij.ne]
  · rw [hl.2 i r s, B.one_index_same R]
  · rw [hp i j r s hij, B.one_index_ne R r s hij.ne']

/-- The common Levi meets the upper radical trivially. -/
private theorem _root_.Langlands.GeneralLinear.BlockShape.eq_one_of_mem_levi_of_mem_unipotent {g : GeneralLinear n R}
    (hm : g ∈ B.leviSubgroup R) (hu : g ∈ B.unipotentSubgroup R) : g = 1 := by
  obtain ⟨m, rfl⟩ := hm
  rw [mem_unipotentSubgroup_iff] at hu
  apply B.ext_index R
  intro i j r s
  by_cases hij : i = j
  · subst hij
    rw [hu.2 i r s, B.one_index_same R]
  · rw [B.leviEmbedding_apply_ne R m r s hij, B.one_index_ne R r s hij]

private theorem _root_.Langlands.GeneralLinear.BlockShape.leviSubgroup_le_parabolic : B.leviSubgroup R ≤ B.parabolic R := by
  rintro _ ⟨m, rfl⟩
  exact (B.leviInParabolic R m).property

private theorem _root_.Langlands.GeneralLinear.BlockShape.unipotentSubgroup_le_parabolic : B.unipotentSubgroup R ≤ B.parabolic R :=
  fun g hg => ((B.mem_unipotentSubgroup_iff R g).1 hg).1

/-- A block diagonal invertible matrix lies in the common Levi. -/
private theorem _root_.Langlands.GeneralLinear.BlockShape.mem_leviSubgroup_of_entries {g : GeneralLinear n R}
    (hg : ∀ x y : Fin n, (B.indexEquiv.symm x).1 ≠ (B.indexEquiv.symm y).1 → g x y = 0) :
    g ∈ B.leviSubgroup R := by
  have hg' : ∀ (i j : Fin B.length) (r : Fin (B.size i)) (s : Fin (B.size j)), i ≠ j →
      g (B.index i r) (B.index j s) = 0 := fun i j r s hij =>
    hg _ _ (by rwa [B.indexEquiv_symm_index, B.indexEquiv_symm_index])
  have hp : g ∈ B.parabolic R :=
    (B.mem_parabolic_iff R g).2 fun i j r s hij => hg' i j r s hij.ne'
  refine ⟨B.leviProjection R ⟨g, hp⟩, ?_⟩
  apply B.ext_index R
  intro i j r s
  by_cases hij : i = j
  · subst hij
    rw [B.leviEmbedding_apply_same R, leviProjection_apply]
  · rw [B.leviEmbedding_apply_ne R _ r s hij, hg' i j r s hij]

/-- Lower block triangular entries with identity diagonal blocks give the opposite radical. -/
private theorem _root_.Langlands.GeneralLinear.BlockShape.mem_oppositeUnipotentSubgroup_of_entries {g : GeneralLinear n R}
    (h₁ : ∀ x y : Fin n, (B.indexEquiv.symm x).1 < (B.indexEquiv.symm y).1 → g x y = 0)
    (h₂ : ∀ x y : Fin n, (B.indexEquiv.symm x).1 = (B.indexEquiv.symm y).1 →
      g x y = (1 : Matrix (Fin n) (Fin n) R) x y) :
    g ∈ B.oppositeUnipotentSubgroup R := by
  rw [mem_oppositeUnipotentSubgroup_iff, mem_oppositeParabolic_iff]
  refine ⟨fun i j r s hij => h₁ _ _ ?_, fun i r s => ?_⟩
  · rwa [B.indexEquiv_symm_index, B.indexEquiv_symm_index]
  · rw [h₂ _ _ (by rw [B.indexEquiv_symm_index, B.indexEquiv_symm_index])]
    exact B.one_index_same R i r s

/-- Upper block triangular entries with identity diagonal blocks give the upper radical. -/
private theorem _root_.Langlands.GeneralLinear.BlockShape.mem_unipotentSubgroup_of_entries {g : GeneralLinear n R}
    (h₁ : ∀ x y : Fin n, (B.indexEquiv.symm y).1 < (B.indexEquiv.symm x).1 → g x y = 0)
    (h₂ : ∀ x y : Fin n, (B.indexEquiv.symm x).1 = (B.indexEquiv.symm y).1 →
      g x y = (1 : Matrix (Fin n) (Fin n) R) x y) :
    g ∈ B.unipotentSubgroup R := by
  rw [mem_unipotentSubgroup_iff, mem_parabolic_iff]
  refine ⟨fun i j r s hij => h₁ _ _ ?_, fun i r s => ?_⟩
  · rwa [B.indexEquiv_symm_index, B.indexEquiv_symm_index]
  · rw [h₂ _ _ (by rw [B.indexEquiv_symm_index, B.indexEquiv_symm_index])]
    exact B.one_index_same R i r s

end Blocks
section Principal
private theorem _root_.Langlands.GeneralLinear.BlockShape.ringHom_one_apply {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    {ι : Type*} [DecidableEq ι] (x y : ι) :
    f ((1 : Matrix ι ι S) x y) = (1 : Matrix ι ι T) x y := by
  by_cases h : x = y
  · subst h
    simp
  · simp [one_apply_ne h]

end Principal
end Langlands.AllFieldBZ.GeneralLinear.BlockShape
