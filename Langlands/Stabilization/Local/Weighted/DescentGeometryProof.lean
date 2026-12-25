import Langlands.Stabilization.Local.Weighted.DescentGeometryStatement
import Langlands.LinearAlgebra.GMFamilySplittingMeasures

/-! # Comparing the direct sums in local descent -/

namespace Langlands.Stabilization.Local.Weighted

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G R M L : Submodule ℝ E}

private theorem relativeOrthogonal_eq {U V K : Submodule ℝ E} (hU : U ≤ K) (hV : V ≤ K) :
    Uᗮ ⊓ K = Vᗮ ⊓ K ↔ U = V := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  simpa only [Submodule.orthogonal_inf_orthogonal_inf_of_le hU,
    Submodule.orthogonal_inf_orthogonal_inf_of_le hV] using
    congrArg (fun X : Submodule ℝ E => Xᗮ ⊓ K) h

omit [FiniteDimensional ℝ E] in
private theorem relativeOrthogonal_sup (X Y K : Submodule ℝ E) :
    (X ⊔ Y)ᗮ ⊓ K = (Xᗮ ⊓ K) ⊓ (Yᗮ ⊓ K) := by
  rw [← Submodule.inf_orthogonal, inf_inf_inf_comm, inf_idem]

private theorem relativeComplementary (hM : M ≤ R) (hL : L ≤ R) (hG : G ≤ R) :
    Disjoint (Mᗮ ⊓ R) (Lᗮ ⊓ R) ∧ (Mᗮ ⊓ R) ⊔ (Lᗮ ⊓ R) = Gᗮ ⊓ R ↔
      M ⊓ L = G ∧ M ⊔ L = R := by
  have h₁ := relativeOrthogonal_eq (sup_le hM hL) (le_refl R)
  rw [relativeOrthogonal_sup, inf_comm Rᗮ, Submodule.inf_orthogonal_eq_bot] at h₁
  have h₂ := relativeOrthogonal_eq
    (sup_le (inf_le_right (a := Mᗮ) (b := R)) (inf_le_right (a := Lᗮ)))
    (inf_le_right (a := Gᗮ))
  rw [relativeOrthogonal_sup, Submodule.orthogonal_inf_orthogonal_inf_of_le hM,
    Submodule.orthogonal_inf_orthogonal_inf_of_le hL,
    Submodule.orthogonal_inf_orthogonal_inf_of_le hG] at h₂
  rw [disjoint_iff, h₁, ← h₂, and_comm]

theorem descentD_ne_zero_iff (hGM : G ≤ M) (hMR : M ≤ R) (hGL : G ≤ L) (hLR : L ≤ R) :
    descentD G R M L ≠ 0 ↔ M ⊓ L = G ∧ M ⊔ L = R := by
  rw [descentD, GMFamily.dDescent, GMFamily.measureFactor_ne_zero_iff
    (inf_le_inf_left R (Submodule.orthogonal_le hGM))
    (inf_le_inf_left R (Submodule.orthogonal_le hGL)), inf_comm R Mᗮ,
    inf_comm R Lᗮ, inf_comm R Gᗮ]
  exact relativeComplementary hMR hLR (hGM.trans hMR)

theorem descentGeometryLaws : DescentGeometryLaws.{u, v} := by
  intro E _ _ _ G R M L hGM hMR hGL hLR
  have hd := descentD_ne_zero_iff hGM hMR hGL hLR
  have ho (X Y : Submodule ℝ E) : Xᗮ = Yᗮ ↔ X = Y := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    simpa using congrArg (fun Z : Submodule ℝ E => Zᗮ) h
  have hs : Mᗮ ⊔ Lᗮ = (M ⊓ L)ᗮ := by
    rw [← ho, ← Submodule.inf_orthogonal]
    simp
  have hc := relativeComplementary (Submodule.orthogonal_le hGM)
    (Submodule.orthogonal_le hGL) (Submodule.orthogonal_le (hGM.trans hMR))
  simp only [Submodule.orthogonal_orthogonal, Submodule.inf_orthogonal, hs, ho] at hc
  have ht : DescentComplementary G R M L ↔ descentD G R M L ≠ 0 := by
    rw [DescentComplementary, hc, hd, and_comm]
  refine ⟨hd, ht, ?_, ?_⟩
  · intro P hGP hPM hPL h
    exact le_antisymm ((le_inf hPM hPL).trans (hd.mp h).1.le) hGP
  · intro H _ ZG ZM ZL
    by_cases h : DescentComplementary G R M L
    · exact ite_eq_left h
    · rw [descentE, ite_eq_right h, not_not.mp (mt ht.mpr h), zero_div]

end Langlands.Stabilization.Local.Weighted
