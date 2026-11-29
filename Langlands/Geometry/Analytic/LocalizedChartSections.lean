import Langlands.Geometry.Analytic.AtlasChartSectionDescent
import Langlands.Geometry.Analytic.CompatibleQuasiIsoReverseIdentities
import Langlands.Geometry.Analytic.SaturatedStrongLocalization

/-! # Chart sections on the localized analytic category -/

noncomputable section

open CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace CompatibleAtlasPresentation

open IndexedAffinoidAtlas.ChartSections

variable {A B : CompatibleAtlasPresentation.{u, v, w} K}

/-- A full quasi-isomorphism between domain-closed presentations induces
a bijection on chart section algebras. -/
theorem chartSectionPullback_bijective_of_quasiIso (f : A ⟶ B)
    (hf : f.toStrongHom.IsQuasiIso)
    (hA : A.presentation.atlas.HasAllLocalDomains) (hB : B.presentation.atlas.HasAllLocalDomains) :
    Function.Bijective (chartSectionPullback f) := by
  let P := hf.reverseChartSelection
  let hP := hf.reverseChartSelection_locallyRefining hB
  let Q := f.toStrongHom.sourceSelectionForTarget P
  let hQ := f.toStrongHom.sourceSelectionForTarget_locallyRefining hA P hP
  let B' : CompatibleAtlasPresentation.{u, v, w} K := ⟨B.presentation.subpresentation P hP⟩
  let A' : CompatibleAtlasPresentation.{u, v, w} K := ⟨A.presentation.subpresentation Q hQ⟩
  let r : B' ⟶ A := hf.reverseCompatibleStrongMap f.coherent hB
  let l : A' ⟶ B' := f.targetSubatlasLift hA P hP
  have hrf : r ≫ f = B.presentation.compatibleSubatlasInclusion P hP :=
    f.reverse_comp hf hB
  have hlr : l ≫ r = A.presentation.compatibleSubatlasInclusion Q hQ :=
    f.lift_comp_reverse hf hA hB
  have h₁ : (chartSectionPullback r).comp (chartSectionPullback f) =
      restrictSelection B.presentation.atlas P hP :=
    (chartSectionPullback_comp r f).symm.trans
      ((congrArg (chartSectionPullback (A := B') (B := B)) hrf).trans
        (chartSectionPullback_subatlasInclusion B P hP))
  have h₂ : (chartSectionPullback l).comp (chartSectionPullback r) =
      restrictSelection A.presentation.atlas Q hQ :=
    (chartSectionPullback_comp l r).symm.trans
      ((congrArg (chartSectionPullback (A := A') (B := A)) hlr).trans
        (chartSectionPullback_subatlasInclusion A Q hQ))
  have hr : Function.Injective (chartSectionPullback r) := by
    intro x y hxy
    apply injective_restrictSelection A.presentation.atlas Q hQ
    rw [← h₂]
    exact congrArg (chartSectionPullback l) hxy
  constructor
  · intro x y hxy
    apply injective_restrictSelection B.presentation.atlas P hP
    rw [← h₁]
    exact congrArg (chartSectionPullback r) hxy
  · intro y
    obtain ⟨x, hx⟩ := (refinementEquiv B.presentation.atlas P hP).surjective
      (chartSectionPullback r y)
    refine ⟨x, hr ?_⟩
    change restrictSelection B.presentation.atlas P hP x = chartSectionPullback r y at hx
    rw [← h₁] at hx
    exact hx

end CompatibleAtlasPresentation

namespace SaturatedAtlasPresentation

/-- The original full chart section functor on saturated presentations. -/
abbrev chartSectionFunctor :
    (SaturatedAtlasPresentation.{u, v, w} K)ᵒᵖ ⥤ CommAlgCat.{max u w} K :=
  compatibleFunctor.op ⋙ CompatibleAtlasPresentation.chartSectionFunctor

private theorem chartSectionFunctor_inverts_quasiIsomorphisms :
    (quasiIsomorphisms (K := K) :
      MorphismProperty (SaturatedAtlasPresentation.{u, v, w} K)).IsInvertedBy
        (chartSectionFunctor (K := K)).rightOp := by
  intro A B f hf
  let a := CompatibleAtlasPresentation.chartSectionPullback (compatibleFunctor.map f)
  let e := AlgEquiv.ofBijective a
    (CompatibleAtlasPresentation.chartSectionPullback_bijective_of_quasiIso
      (compatibleFunctor.map f) hf A.hasAllLocalDomains B.hasAllLocalDomains)
  change IsIso ((CommAlgCat.isoMk e).hom.op)
  infer_instance

/-- The actual chart section functor descends to all localized analytic arrows. -/
def localizedChartSectionFunctor :
    (LocalizedCategory.{u, v, w} (K := K))ᵒᵖ ⥤ CommAlgCat.{max u w} K :=
  (descend chartSectionFunctor.rightOp chartSectionFunctor_inverts_quasiIsomorphisms).leftOp

@[simp]
theorem localizationFunctor_op_localizedChartSectionFunctor :
    (localizationFunctor (K := K)).op ⋙ localizedChartSectionFunctor = chartSectionFunctor := by
  have h := congrArg Functor.leftOp
    (localizationFunctor_descend (chartSectionFunctor (K := K)).rightOp
      chartSectionFunctor_inverts_quasiIsomorphisms)
  exact h.trans (Functor.rightOp_leftOp_eq _)

@[simp]
theorem localizedChartSectionFunctor_map {A B : SaturatedAtlasPresentation.{u, v, w} K}
    (f : A ⟶ B) :
    localizedChartSectionFunctor.map (localizationFunctor.map f).op = chartSectionFunctor.map f.op :=
  Functor.congr_hom localizationFunctor_op_localizedChartSectionFunctor f.op

end SaturatedAtlasPresentation
end Langlands.Analytic
