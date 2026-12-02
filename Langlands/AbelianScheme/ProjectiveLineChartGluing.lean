import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line

/-! # Gluing morphisms out of the projective line along its two charts -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace Langlands.AbelianScheme

variable (S : Scheme.{u})

/-- The open cover of `ℙ¹_S` by the affine chart (`true`) and the chart at infinity (`false`). -/
def projectiveLineChartCover : (ProjectiveLine S).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ ↦ 𝔸(PUnit.{u + 1}; S))
    (fun b ↦ cond b (ProjectiveLine.affineChart S) (ProjectiveLine.infinityChart S))
    (fun x ↦ by
      have hx : x ∈ (ProjectiveLine.affineChart S).opensRange ⊔
          (ProjectiveLine.infinityChart S).opensRange := by
        rw [ProjectiveLine.opensRange_affineChart_sup_opensRange_infinityChart]
        trivial
      rcases hx with hx | hx
      · obtain ⟨y, hy⟩ := hx
        exact ⟨true, y, hy⟩
      · obtain ⟨y, hy⟩ := hx
        exact ⟨false, y, hy⟩)
    (by rintro (_ | _) <;> dsimp only [cond] <;> infer_instance)

/-- Two morphisms out of `ℙ¹_S` agreeing on both charts are equal. -/
lemma projectiveLine_hom_ext {W : Scheme.{u}} {F G : ProjectiveLine S ⟶ W}
    (h₀ : ProjectiveLine.affineChart S ≫ F = ProjectiveLine.affineChart S ≫ G)
    (hI : ProjectiveLine.infinityChart S ≫ F = ProjectiveLine.infinityChart S ≫ G) : F = G :=
  (projectiveLineChartCover S).hom_ext _ _ (by rintro (_ | _) <;> assumption)

/-- **Gluing morphisms on `ℙ¹_S`.** Morphisms `f₀ fI : 𝔸¹_S ⟶ W` that agree on the overlap
`D(t) ⊆ 𝔸¹_S`, seen in the chart at infinity through `z = t⁻¹`, glue to a morphism `ℙ¹_S ⟶ W`
that restricts to `f₀` on the affine chart and to `fI` on the chart at infinity. -/
lemma exists_projectiveLine_glue {W : Scheme.{u}} (f₀ fI : 𝔸(PUnit.{u + 1}; S) ⟶ W)
    (h : (𝔸(PUnit.{u + 1}; S).basicOpen (AffineSpace.coord S PUnit.unit)).ι ≫ f₀ =
      AffineSpace.homOfVector
        ((𝔸(PUnit.{u + 1}; S).basicOpen (AffineSpace.coord S PUnit.unit)).ι ≫
          𝔸(PUnit.{u + 1}; S) ↘ S)
        (fun _ ↦ Units.val (𝔸(PUnit.{u + 1}; S).basicOpenUnit (AffineSpace.coord S PUnit.unit))⁻¹) ≫
        fI) :
    ∃ F : ProjectiveLine S ⟶ W,
      ProjectiveLine.affineChart S ≫ F = f₀ ∧ ProjectiveLine.infinityChart S ≫ F = fI := by
  have hP := ProjectiveLine.isPullback_affineChart_infinityChart S
  let f : ∀ b : (projectiveLineChartCover S).I₀, (projectiveLineChartCover S).X b ⟶ W :=
    fun b ↦ cond b f₀ fI
  have hf : ∀ x y, pullback.fst ((projectiveLineChartCover S).f x)
      ((projectiveLineChartCover S).f y) ≫ f x =
      pullback.snd _ _ ≫ f y := by
    rintro (_ | _) (_ | _)
    · rw [fst_eq_snd_of_mono_eq]
    · rw [← cancel_epi hP.isoPullback.hom]
      change hP.isoPullback.hom ≫ pullback.fst (ProjectiveLine.infinityChart S)
        (ProjectiveLine.affineChart S) ≫ fI =
        hP.isoPullback.hom ≫ pullback.snd (ProjectiveLine.infinityChart S)
          (ProjectiveLine.affineChart S) ≫ f₀
      rw [hP.isoPullback_hom_fst_assoc, hP.isoPullback_hom_snd_assoc, h]
    · rw [← cancel_epi hP.flip.isoPullback.hom]
      change hP.flip.isoPullback.hom ≫ pullback.fst (ProjectiveLine.affineChart S)
        (ProjectiveLine.infinityChart S) ≫ f₀ =
        hP.flip.isoPullback.hom ≫ pullback.snd (ProjectiveLine.affineChart S)
          (ProjectiveLine.infinityChart S) ≫ fI
      rw [hP.flip.isoPullback_hom_fst_assoc, hP.flip.isoPullback_hom_snd_assoc, h]
    · rw [fst_eq_snd_of_mono_eq]
  exact ⟨(projectiveLineChartCover S).glueMorphisms f hf,
    (projectiveLineChartCover S).ι_glueMorphisms f hf true,
    (projectiveLineChartCover S).ι_glueMorphisms f hf false⟩


end Langlands.AbelianScheme
