import Langlands.Geometry.Analytic.SchemeAnalytificationSiteMorphism
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-! # The separated objects form a dense subsite of the small étale site -/

noncomputable section

universe u a b

namespace Langlands.Analytic.SchemeAnalytification

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open SaturatedAtlasPresentation

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (X : (separatedLocallyFiniteTypeOver K).FullSubcategory)

local notation "F" => separatedAlgebraicEtaleForget K X
local notation "J" => separatedAlgebraicEtaleTopology K X
local notation "Jₑ" => Scheme.smallEtaleTopology X.obj.left

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The inclusion retains all morphisms over the algebraic base scheme. -/
def separatedAlgebraicEtaleForgetFullyFaithful : (F).FullyFaithful where
  preimage {U V} f := by
    let l : U.left.obj.left ⟶ V.left.obj.left := f.left
    have hU : U.hom.hom.left ≫ X.obj.hom = U.left.obj.hom := Over.w U.hom.hom
    have hV : V.hom.hom.left ≫ X.obj.hom = V.left.obj.hom := Over.w V.hom.hom
    have hf : l ≫ V.hom.hom.left = U.hom.hom.left := MorphismProperty.Over.w f
    let g : U.left ⟶ V.left := ObjectProperty.homMk (Over.homMk l (by
      rw [← hV, ← Category.assoc, hf, hU]))
    exact MorphismProperty.Over.homMk g
      ((separatedLocallyFiniteTypeOver K).ι.map_injective (Over.OverMorphism.ext hf))
  map_preimage f := MorphismProperty.Over.Hom.ext rfl
  preimage_map f := by
    apply MorphismProperty.Over.Hom.ext
    exact (separatedLocallyFiniteTypeOver K).ι.map_injective (Over.OverMorphism.ext rfl)

instance : (F).Full := (separatedAlgebraicEtaleForgetFullyFaithful K X).full

instance : (F).Faithful := (separatedAlgebraicEtaleForgetFullyFaithful K X).faithful

private def affineEtaleSeparated (U : X.obj.left.AffineEtale) : SeparatedAlgebraicEtale K X := by
  let V := (Scheme.AffineEtale.Spec X.obj.left).obj U
  let : Etale V.hom := V.prop
  let : LocallyOfFiniteType X.obj.hom := X.property.1
  let : IsAffine V.left := inferInstanceAs (IsAffine (Spec (unop U.left)))
  let : V.left.IsSeparated := inferInstance
  let s : V.left ⟶ Spec (CommRingCat.of K) := V.hom ≫ X.obj.hom
  have hs : IsSeparated s := by
    let : IsSeparated (s ≫ terminal.from (Spec (CommRingCat.of K))) := by
      rw [terminal.comp_from]
      infer_instance
    exact IsSeparated.of_comp s (terminal.from (Spec (CommRingCat.of K)))
  let W : (separatedLocallyFiniteTypeOver K).FullSubcategory :=
    ⟨Over.mk s, inferInstanceAs (LocallyOfFiniteType s), hs⟩
  exact MorphismProperty.Over.mk ⊤ (ObjectProperty.homMk (Over.homMk V.hom rfl) : W ⟶ X)
    V.prop

/-- The known affine étale covers are covers by separated objects. -/
instance separatedAlgebraicEtaleForget_isCoverDense : (F).IsCoverDense Jₑ where
  is_cover U := by
    apply (Jₑ).superset_covering ?_
      (Functor.is_cover_of_isCoverDense (Scheme.AffineEtale.Spec X.obj.left) Jₑ U)
    intro V f hf
    obtain ⟨⟨W, l, m, h⟩⟩ := hf
    exact ⟨⟨affineEtaleSeparated K X W, l, m, h⟩⟩

/-- The separated étale site has the topology of a dense subsite. -/
instance separatedAlgebraicEtaleForget_isDenseSubsite : (F).IsDenseSubsite J Jₑ := by
  dsimp only [separatedAlgebraicEtaleTopology]
  infer_instance

variable (A : Type a) [Category.{b} A] [HasLimitsOfSize.{u, u + 1} A]

instance : (restrictAlgebraicEtaleSheaf K X A).IsEquivalence := by
  unfold restrictAlgebraicEtaleSheaf
  let (U : (X.obj.left.Etale)ᵒᵖ) : HasLimitsOfShape (StructuredArrow U (F).op) A :=
    inferInstance
  infer_instance

/-- Restriction to the separated objects presents the full small étale sheaf category. -/
def separatedAlgebraicEtaleSheafEquivalence : Sheaf Jₑ A ≌ Sheaf J A :=
  (restrictAlgebraicEtaleSheaf K X A).asEquivalence

variable (hSmall : StrongEtaleSmallIndexComparisonStatement.{u})
  [HasWeakSheafify (etaleTopology ((localizedAnalytification K).obj X)) A]
  [∀ P : (SeparatedAlgebraicEtale K X)ᵒᵖ ⥤ A,
    (separatedEtaleAnalytification K X hSmall).op.HasLeftKanExtension P]

/-- The analytic direct image extended to the full algebraic small étale site. -/
def fullAnalyticEtaleDirectImage :
    Sheaf (etaleTopology ((localizedAnalytification K).obj X)) A ⥤ Sheaf Jₑ A :=
  separatedAnalyticEtaleDirectImage K X hSmall A ⋙
    (separatedAlgebraicEtaleSheafEquivalence K X A).inverse

/-- Analytification is inverse image for the adjunction on the full small étale site. -/
def fullAnalyticEtaleAdjunction :
    analyticEtaleSheaf K X hSmall A ⊣ fullAnalyticEtaleDirectImage K X A hSmall :=
  (separatedAlgebraicEtaleSheafEquivalence K X A).toAdjunction.comp
    (separatedAnalyticEtaleAdjunction K X hSmall A)

end Langlands.Analytic.SchemeAnalytification
