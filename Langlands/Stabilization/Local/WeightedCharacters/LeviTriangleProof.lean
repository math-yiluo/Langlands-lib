import Langlands.Stabilization.Local.WeightedCharacters.LeviTriangle
import Langlands.Stabilization.Local.WeightedCharacters.DecompositionProof
import Langlands.LinearAlgebra.GMFamilyCentralSlice

/-! # The two products of relative volumes in Levi descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Classical Langlands.GMFamily

universe u v

namespace LeviTriangle

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem nonzero {U W : Submodule ℝ E} :
    measureFactor U W (U ⊔ W) ≠ 0 ↔ Disjoint U W := by
  rw [measureFactor_ne_zero_iff le_sup_left le_sup_right, and_iff_left rfl]

/-- Rebracketing also holds when the sum is not direct. -/
theorem volume_assoc (U W Y : Submodule ℝ E) :
    measureFactor U W (U ⊔ W) * measureFactor (U ⊔ W) Y (U ⊔ W ⊔ Y) =
    measureFactor W Y (W ⊔ Y) * measureFactor U (W ⊔ Y) (U ⊔ (W ⊔ Y)) := by
  by_cases h : Disjoint U W ∧ Disjoint (U ⊔ W) Y
  · exact measureFactor_assoc h.1 h.2
  have h' : ¬ (Disjoint W Y ∧ Disjoint U (W ⊔ Y)) := fun e =>
    h ⟨e.2.mono_right le_sup_left, e.1.disjoint_sup_left_of_disjoint_sup_right e.2⟩
  rw [← nonzero, ← nonzero, ← mul_ne_zero_iff, not_not] at h h'
  exact h.trans h'.symm

private theorem unit_volume (U : Submodule ℝ E) :
    gramVolume (fun i => ((stdOrthonormalBasis ℝ U i : U) : E)) = 1 := by
  have aux {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ U) : gramVolume b = 1 := by
    change Real.sqrt (Matrix.gram ℝ b).det = 1
    rw [Matrix.gram_eq_one_iff_orthonormal.mpr b.orthonormal, Matrix.det_one, Real.sqrt_one]
  rw [gramVolume_subtype, aux]

theorem volume_orthogonal {K X : Submodule ℝ E} (h : X ≤ Kᗮ) :
    measureFactor K X (K ⊔ X) = 1 := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq K X
  rw [(K.orthogonal_disjoint.mono_right h).eq_bot, finrank_bot, add_zero] at hd
  rw [measureFactor, ite_eq_left hd.symm, gramVolume_sumElim_of_orthogonal,
    unit_volume, unit_volume, one_mul]
  intro i j
  exact Submodule.inner_right_of_mem_orthogonal (stdOrthonormalBasis ℝ K i).property
    (h (stdOrthonormalBasis ℝ X j).property)

/-- Passing to the relative spaces over `K` in the second factor. -/
theorem relative_volume (M K L : Submodule ℝ E) (h : K ≤ L) :
    measureFactor M K (M ⊔ K) *
      measureFactor (Kᗮ ⊓ (M ⊔ K)) (Kᗮ ⊓ L) (Kᗮ ⊓ (M ⊔ L)) =
      measureFactor M L (M ⊔ L) := by
  let X := Kᗮ ⊓ (M ⊔ K)
  let Y := Kᗮ ⊓ L
  have hX : X ≤ Kᗮ := inf_le_left
  have hY : Y ≤ Kᗮ := inf_le_left
  have hXY : X ⊔ Y ≤ Kᗮ := sup_le hX hY
  have hP : K ⊔ X = M ⊔ K := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection le_sup_right
  have hL : K ⊔ Y = L := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h
  have hG : M ⊔ K ⊔ Y = M ⊔ L := by rw [sup_assoc, hL]
  have hG' : K ⊔ (X ⊔ Y) = M ⊔ L := by rw [← sup_assoc, hP, hG]
  have hrel : Kᗮ ⊓ (M ⊔ L) = X ⊔ Y := by
    rw [← hG', inf_comm, sup_comm K, sup_inf_assoc_of_le _ hXY,
      K.inf_orthogonal_eq_bot, sup_bot_eq]
  have h₁ := volume_assoc M K Y
  rw [volume_orthogonal hY, one_mul, hL, hG] at h₁
  have h₂ := volume_assoc K X Y
  rw [volume_orthogonal hX, one_mul, volume_orthogonal hXY, mul_one, hP, hG] at h₂
  rw [hrel, ← h₂]
  exact h₁

variable {Λ : Type v} [SemilatticeSup Λ] (V : Λ → Submodule ℝ E)

theorem product (hV : ∀ i j, V (i ⊔ j) = V i ⊔ V j) (g m k l p : Λ) :
    d V p m k * dAbove V k g p l = if k ≤ l ∧ p = m ⊔ k then d V g m l else 0 := by
  by_cases hp : m ⊔ k = p
  · subst p
    by_cases hk : k ≤ l
    · have h : m ⊔ k ⊔ l = m ⊔ l := by rw [sup_assoc, sup_eq_right.mpr hk]
      have hkl : V k ≤ V l := sup_eq_right.mp ((hV k l).symm.trans
        (congrArg V (sup_eq_right.mpr hk)))
      by_cases hg : m ⊔ l = g
      · subst g
        rw [ite_eq_left ⟨hk, rfl⟩, d, dAbove, d, ite_eq_left rfl, ite_eq_left ⟨le_sup_right, hk, h⟩,
          ite_eq_left rfl, hV, hV]
        exact relative_volume _ _ _ hkl
      · simp [d, dAbove, hk, h, hg]
    · simp [dAbove, hk]
  · simp [d, hp, Ne.symm hp]

end LeviTriangle

open LeviTriangle

theorem leviTriangle : LeviTriangleStatement.{u, v} := by
  intro E _ _ _ Λ _ _ V hV g m k l
  refine ⟨product V hV g m k l, ?_⟩
  simp_rw [product V hV]
  by_cases h : k ≤ l <;> simp [h]

end Langlands.Stabilization.Local.WeightedCharacters
