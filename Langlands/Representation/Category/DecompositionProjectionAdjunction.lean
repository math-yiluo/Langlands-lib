import Langlands.Representation.Category.DecompositionCentralProjectors
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.SmoothRep

universe uG uV uI

variable {G : Type uG} [Group G] [TopologicalSpace G] {Index : Type uI}
  {factor : Index → ObjectProperty (SmoothRep.{0, uG, uV} ℂ G)}
  (decomposition : Renard.IsCategoryDecomposition factor)

private abbrev chosenComponents (object : SmoothRep.{0, uG, uV} ℂ G) :=
  (decomposition.1 object).choose

private abbrev chosenInclusion (object : SmoothRep.{0, uG, uV} ℂ G) :=
  (decomposition.1 object).choose_spec.choose

private def chosenColimit (object : SmoothRep.{0, uG, uV} ℂ G) :
    IsColimit (Cofan.mk object (chosenInclusion decomposition object)) :=
  (decomposition.1 object).choose_spec.choose_spec.2.some

private def chosenFactor (index : Index) (object : SmoothRep.{0, uG, uV} ℂ G) :
    (factor index).FullSubcategory :=
  ⟨chosenComponents decomposition object index,
    (decomposition.1 object).choose_spec.choose_spec.1 index⟩

private def projectionHomEquiv (index : Index) (source : (factor index).FullSubcategory)
    (target : SmoothRep.{0, uG, uV} ℂ G) :
    ((factor index).ι.obj source ⟶ target) ≃ (source ⟶ chosenFactor decomposition index target) := by
  classical
  let colimit := chosenColimit decomposition target
  let project := cofanProjection colimit index
  refine
    { toFun := fun morphism => ObjectProperty.homMk (morphism ≫ project)
      invFun := fun morphism => morphism.hom ≫ chosenInclusion decomposition target index
      left_inv := ?_
      right_inv := ?_ }
  · intro morphism
    exact comp_cofanComponent decomposition.2 (decomposition.1 target).choose_spec.choose_spec.1
      colimit morphism index source.property
  · intro morphism
    apply ObjectProperty.hom_ext
    change (morphism.hom ≫ chosenInclusion decomposition target index) ≫ project = morphism.hom
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun endomorphism => morphism.hom ≫ endomorphism)
        (inj_cofanProjection_self colimit index)).trans (Category.comp_id _))

private theorem projectionHomEquiv_naturality (index : Index)
    (source nextSource : (factor index).FullSubcategory)
    (target : SmoothRep.{0, uG, uV} ℂ G) (morphism : source ⟶ nextSource)
    (outgoing : (factor index).ι.obj nextSource ⟶ target) :
    projectionHomEquiv decomposition index source target
        ((factor index).ι.map morphism ≫ outgoing) =
      morphism ≫ projectionHomEquiv decomposition index nextSource target outgoing := by
  classical
  apply ObjectProperty.hom_ext
  exact Category.assoc morphism.hom outgoing (cofanProjection (chosenColimit decomposition target) index)

def decompositionProjectionFunctor (index : Index) :
    SmoothRep.{0, uG, uV} ℂ G ⥤ (factor index).FullSubcategory :=
  Adjunction.rightAdjointOfEquiv (F := (factor index).ι) (projectionHomEquiv decomposition index)
    (projectionHomEquiv_naturality decomposition index)

def decompositionInclusionProjectionAdjunction (index : Index) :
    (factor index).ι ⊣ decompositionProjectionFunctor decomposition index :=
  Adjunction.adjunctionOfEquivRight (projectionHomEquiv decomposition index)
    (projectionHomEquiv_naturality decomposition index)

end Langlands.SmoothRep
