import Langlands.Shimura.RestrictedLevelGaloisColimit
import Langlands.Shimura.LevelHeckeScalarExtension
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Scalar extension of restricted level colimits -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.RestrictedLevelColimit

open CompactOpenLevel

variable {k L : Type} [Field k] [Field L]

/-- Extension of scalars on modules using the chosen algebra instance in the tensor products. -/
def extensionUsingAlgebra (A : Algebra k L) : ModuleCat.{0} k ⥤ ModuleCat.{0} L :=
  letI := A
  { obj := fun X => ModuleCat.of L (L ⊗[k] X)
    map := fun f => ModuleCat.ofHom (f.hom.baseChange L)
    map_id := by
      intro X
      apply ModuleCat.hom_ext
      exact LinearMap.baseChange_id (A := L)
    map_comp := by
      intro X Y Z f g
      apply ModuleCat.hom_ext
      exact LinearMap.baseChange_comp (A := L) f.hom g.hom }

variable [Algebra k L]

theorem extensionUsingAlgebra_eq :
    extensionUsingAlgebra (inferInstance : Algebra k L) = ModuleCat.extendScalars (algebraMap k L) := by
  have h : ModuleCat.extendScalars (algebraMap k L) =
      extensionUsingAlgebra (algebraMap k L).toAlgebra := rfl
  rw [h, toAlgebra_algebraMap]

variable {G : Type} [Group G] [TopologicalSpace G]
  {P : CategoryTheory.ObjectProperty (CompactOpenLevel G)}
  (F : P.FullSubcategoryᵒᵖ ⥤ ModuleCat.{0} k)

local notation "extend" => extensionUsingAlgebra (inferInstance : Algebra k L)

local instance : PreservesColimits extend := by
  rw [extensionUsingAlgebra_eq]
  infer_instance

/-- The extension of a restricted level colimit is the colimit of the scalar-extended diagram. -/
def colimitScalarExtensionIso :
    (extend).obj (colimit (diagram F)) ≅ colimit (diagram (F ⋙ extend)) :=
  preservesColimitIso extend (diagram F)

@[reassoc]
theorem ι_colimitScalarExtensionIso_inv (U : P.FullSubcategory) :
    ι (F ⋙ extend) U ≫ (colimitScalarExtensionIso F (L := L)).inv = (extend).map (ι F U) :=
  ι_preservesColimitIso_inv extend (diagram F) (op ⟨U.obj, U.property⟩)

variable [IsTopologicalGroup G] [IsConjStable P]

/-- The colimit comparison respects translation by every element of the indexing group. -/
theorem translate_colimitScalarExtensionIso_inv (g : G) :
    translate (F ⋙ extend) g ≫ (colimitScalarExtensionIso F (L := L)).inv =
      (colimitScalarExtensionIso F (L := L)).inv ≫ (extend).map (translate F g) := by
  apply hom_ext (F ⋙ extend)
  intro U
  rw [ι_translate_assoc, ι_colimitScalarExtensionIso_inv, ι_colimitScalarExtensionIso_inv_assoc,
    ← Functor.map_comp, Functor.comp_map, ← Functor.map_comp, ι_translate]

omit [IsTopologicalGroup G] [IsConjStable P] in
theorem isLevelTrivial_extension (hF : IsLevelTrivial F) :
    IsLevelTrivial (F ⋙ extend) := by
  intro U g hg
  rw [Functor.comp_map, hF U g hg]
  exact (extend).map_id _

open Langlands.Cohomology (baseChangeRepresentation)

/-- The colimit comparison is equivariant for the original group of transporters. -/
def colimitScalarExtensionRepresentationEquiv (hF : IsLevelTrivial F) :
    (smoothRep (F ⋙ extend) (isLevelTrivial_extension F hF)).representation.Equiv
      (baseChangeRepresentation L (smoothRep F hF).representation) :=
  Representation.Equiv.mk (colimitScalarExtensionIso F (L := L)).symm.toLinearEquiv
    (fun g => congrArg ModuleCat.Hom.hom (translate_colimitScalarExtensionIso_inv F g))

/-- Regard a module as an object equipped with the trivial action of the trivial monoid. -/
def trivialModuleAction (R : Type) [CommRing R] :
    ModuleCat.{0} R ⥤ Action (ModuleCat.{0} R) (PUnit : Type) where
  obj := Action.trivial (PUnit : Type)
  map f := ⟨f, fun _ => by
    change 𝟙 _ ≫ f = f ≫ 𝟙 _
    simp⟩

omit [IsTopologicalGroup G] [IsConjStable P] in
theorem isLevelTrivial_trivialModuleAction (hF : IsLevelTrivial F) :
    IsLevelTrivial (F ⋙ trivialModuleAction k) := by
  intro U g hg
  rw [Functor.comp_map, hF U g hg]
  exact (trivialModuleAction k).map_id _

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-vector comparison is preserved and reflected by field extension. -/
theorem fixedVectorComparison_scalarExtension_iff (hF : IsLevelTrivial F)
    (U : P.FullSubcategory) :
    FixedVectorComparison (F ⋙ ModuleCat.extendScalars (algebraMap k L)) U ↔
      FixedVectorComparison F U := by
  rw [← extensionUsingAlgebra_eq]
  let F' := F ⋙ extend
  let hF' := isLevelTrivial_extension (L := L) F hF
  let A := F ⋙ trivialModuleAction k
  let A' := F' ⋙ trivialModuleAction L
  let hA := isLevelTrivial_trivialModuleAction F hF
  let hA' := isLevelTrivial_trivialModuleAction F' hF'
  let H := U.obj.subgroup
  let f : F.obj (op U) →ₗ[k] fixedVectors (smoothRep F hF).representation H :=
    fixedLegLinear A hA U
  let f' : (L ⊗[k] (F.obj (op U))) →ₗ[L] fixedVectors (smoothRep F' hF').representation H :=
    fixedLegLinear A' hA' U
  let eFix := fixedVectorsEquiv (colimitScalarExtensionRepresentationEquiv (L := L) F hF) H
  let eBase := LevelHecke.fixedVectorsBaseChangeEquiv L (smoothRep F hF).representation
    (smoothRep F hF).isSmooth H
  have he : eFix.toLinearMap.comp f' = eBase.toLinearMap.comp (f.baseChange L) := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul l x =>
      apply Subtype.ext
      change (colimitScalarExtensionIso F (L := L)).inv.hom ((ι F' U).hom (l ⊗ₜ x)) =
        (LevelHecke.fixedVectorsBaseChangeEquiv L (smoothRep F hF).representation
          (smoothRep F hF).isSmooth H (f.baseChange L (l ⊗ₜ x))).1
      rw [LevelHecke.coe_fixedVectorsBaseChangeEquiv, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul]
      exact congrArg (fun m => m.hom (l ⊗ₜ x)) (ι_colimitScalarExtensionIso_inv F U)
    | add x y hx hy => simp only [map_add, hx, hy]
  have hb : Function.Bijective f' ↔ Function.Bijective (f.baseChange L) := by
    calc
      _ ↔ Function.Bijective (eFix.toLinearMap.comp f') := (eFix.bijective.of_comp_iff' f').symm
      _ ↔ Function.Bijective (eBase.toLinearMap.comp (f.baseChange L)) :=
        Iff.of_eq (congrArg (fun m => Function.Bijective (m : _ →ₗ[L] _)) he)
      _ ↔ _ := eBase.bijective.of_comp_iff' (f.baseChange L)
  exact (fixedVectorComparison_iff_bijective A' hA' U).trans
    (hb.trans ((Module.FaithfullyFlat.lTensor_bijective_iff_bijective (f := f) (M := L)).trans
      (fixedVectorComparison_iff_bijective A hA U).symm))

end Langlands.Shimura.RestrictedLevelColimit
