import Langlands.Endoscopy.CoTempered.IntertwiningAubertProof

/-! # Aubert duality of normalized intertwining operators

This file proves `NormalizedAubertStatement` (Corollary B.3.3 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin).
-/

namespace Langlands.Endoscopy.CoTempered
open CategoryTheory

universe u v

theorem normalizedAubert : NormalizedAubertStatement.{u, v} := by
  intro H _ _ L _ _ Q QL D _ _ I _ _ X Y Z X' τ τw ιX ιY ιZ T E U E' e hE hdef hT hU hEne hirr
    hrank
  obtain ⟨c₀, hc₀, hT'⟩ := intertwiningAubert Q D ιX ιY T U hdef hT hU
  obtain ⟨d, hd, -⟩ := countableDimensionalSchur τ.obj.representation hrank hirr
    (SmoothRep.hom (E'.inv ≫ e).hom)
  have h1 : E'.inv ≫ e = d • 𝟙 τ := by
    apply smoothHom_ext
    rw [smoothHom_smul, smoothHom_id, hd]
    rfl
  have he : e = d • E'.hom := by
    calc e = E'.hom ≫ E'.inv ≫ e := by simp
      _ = E'.hom ≫ (d • 𝟙 τ) := by rw [h1]
      _ = d • E'.hom := by simp
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at he
    apply dualMap_ne_zero D ιY ιZ hEne
    rw [hE, he, I.map_zero]
  refine ⟨c₀ * d, mul_ne_zero hc₀ hd0, ?_⟩
  rw [dualMap_comp D ιX ιY ιZ, hT', hE, he, Functor.map_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]

end Langlands.Endoscopy.CoTempered
