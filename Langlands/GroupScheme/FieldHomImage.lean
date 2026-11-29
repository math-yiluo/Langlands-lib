import Langlands.GroupScheme.SchematicImageOver
import Langlands.GroupScheme.DominantHomFaithfullyFlat
import Mathlib.AlgebraicGeometry.Group.Smooth

/-! # Schematic images of group homomorphisms over a field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SchematicImageOver

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H)
  [QuasiCompact f.hom.hom.left]

private theorem exists_fieldMul :
    ∃ m : image f.hom.hom ⊗ image f.hom.hom ⟶ image f.hom.hom,
      m ≫ inclusion f.hom.hom = (inclusion f.hom.hom ⊗ₘ inclusion f.hom.hom) ≫ μ[H.X] := by
  have : IsSchemeTheoreticallyDominant
      (projection f.hom.hom ⊗ₘ projection f.hom.hom).left :=
    ImageGeneration.isSchemeTheoreticallyDominant_tensorHom (projection f.hom.hom)
  refine exists_over_factor_of_schematic_precomp (inclusion f.hom.hom)
    (projection f.hom.hom ⊗ₘ projection f.hom.hom) _ (μ[G.X] ≫ projection f.hom.hom) ?_
  rw [Category.assoc, projection_inclusion, IsMonHom.mul_hom,
    tensorHom_comp_tensorHom_assoc, projection_inclusion]

private theorem exists_fieldInv :
    ∃ i : image f.hom.hom ⟶ image f.hom.hom,
      i ≫ inclusion f.hom.hom = inclusion f.hom.hom ≫ ι[H.X] := by
  refine exists_over_factor_of_schematic_precomp (inclusion f.hom.hom)
    (projection f.hom.hom) _ (ι[G.X] ≫ projection f.hom.hom) ?_
  rw [← Category.assoc (projection f.hom.hom), Category.assoc (ι[G.X]), projection_inclusion]
  exact (GrpObj.inv_hom f.hom.hom).symm

/-- The schematic image of a quasi-compact group homomorphism over a field. -/
def fieldGroup : GroupScheme (Spec (CommRingCat.of k)) where
  X := image f.hom.hom
  grp := Langlands.CategoryTheory.GroupObjectDescent.grpObjOfMono
    (inclusion f.hom.hom) (η[G.X] ≫ projection f.hom.hom)
    (exists_fieldMul f).choose (exists_fieldInv f).choose
    (by rw [Category.assoc, projection_inclusion, IsMonHom.one_hom])
    (exists_fieldMul f).choose_spec (exists_fieldInv f).choose_spec

/-- The inclusion of the schematic image as a closed subgroup. -/
def fieldGroupInclusion : fieldGroup f ⟶ H :=
  Grp.homMk'' (A := fieldGroup f) (B := H) (inclusion f.hom.hom)
    (by change (η[G.X] ≫ projection f.hom.hom) ≫ inclusion f.hom.hom = η[H.X]
        rw [Category.assoc, projection_inclusion, IsMonHom.one_hom])
    (exists_fieldMul f).choose_spec

/-- The original homomorphism with target restricted to the schematic image. -/
def fieldGroupProjection : G ⟶ fieldGroup f := by
  refine Grp.homMk'' (A := G) (B := fieldGroup f) (projection f.hom.hom) rfl ?_
  let p := projection f.hom.hom
  let i := inclusion f.hom.hom
  apply (cancel_mono i).mp
  change (μ[G.X] ≫ p) ≫ i = (p ⊗ₘ p) ≫ (exists_fieldMul f).choose ≫ i
  rw [Category.assoc, (exists_fieldMul f).choose_spec]
  simp only [p, i, tensorHom_comp_tensorHom_assoc, projection_inclusion, IsMonHom.mul_hom]

@[simp]
theorem fieldGroupInclusion_hom : (fieldGroupInclusion f).hom.hom = inclusion f.hom.hom :=
  rfl

@[simp]
theorem fieldGroupProjection_hom : (fieldGroupProjection f).hom.hom = projection f.hom.hom :=
  rfl

@[reassoc (attr := simp)]
theorem fieldGroupProjection_inclusion : fieldGroupProjection f ≫ fieldGroupInclusion f = f :=
  Grp.hom_ext _ _ (projection_inclusion f.hom.hom)

instance : IsClosedImmersion (fieldGroupInclusion f).hom.hom.left :=
  inferInstanceAs (IsClosedImmersion (inclusion f.hom.hom).left)

instance : QuasiCompact (fieldGroupProjection f).hom.hom.left :=
  inferInstanceAs (QuasiCompact (projection f.hom.hom).left)

instance : IsSchemeTheoreticallyDominant (fieldGroupProjection f).hom.hom.left :=
  inferInstanceAs (IsSchemeTheoreticallyDominant (projection f.hom.hom).left)

instance [LocallyOfFiniteType H.X.hom] : LocallyOfFiniteType (fieldGroup f).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (f.hom.hom.left.imageι ≫ H.X.hom))

/-- The image of a smooth group is smooth. -/
theorem smooth_fieldGroup [Smooth G.X.hom] [LocallyOfFiniteType H.X.hom] :
    Smooth (fieldGroup f).X.hom := by
  let p := (fieldGroupProjection f).hom.hom
  have : GeometricallyReduced G.X.hom :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth _
  have : GeometricallyReduced (p.left ≫ (fieldGroup f).X.hom) := by
    rw [Over.w]
    infer_instance
  have : GeometricallyReduced (fieldGroup f).X.hom :=
    ImageGeneration.geometricallyReduced_of_isSchemeTheoreticallyDominant
      p.left (fieldGroup f).X.hom
  let : GrpObj (Over.mk (fieldGroup f).X.hom) := inferInstanceAs (GrpObj (fieldGroup f).X)
  exact smooth_of_grpObj (fieldGroup f).X.hom

/-- Over an algebraically closed field, a smooth group's schematic image factor
is an fppf morphism. -/
theorem fieldGroupProjection_fppf [IsAlgClosed k] [Smooth G.X.hom]
    [LocallyOfFiniteType H.X.hom] :
    Flat (fieldGroupProjection f).hom.hom.left ∧
      Surjective (fieldGroupProjection f).hom.hom.left ∧
      LocallyOfFinitePresentation (fieldGroupProjection f).hom.hom.left := by
  let q := fieldGroupProjection f
  have : Smooth (fieldGroup f).X.hom := smooth_fieldGroup f
  have : IsReduced (fieldGroup f).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      k (fieldGroup f).X.left (fieldGroup f).X.hom
  have : IsLocallyNoetherian (fieldGroup f).X.left :=
    LocallyOfFiniteType.isLocallyNoetherian (fieldGroup f).X.hom
  have : LocallyOfFiniteType q.hom.hom.left := by
    have : LocallyOfFiniteType (q.hom.hom.left ≫ (fieldGroup f).X.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp q.hom.hom.left (fieldGroup f).X.hom
  have : LocallyOfFinitePresentation q.hom.hom.left := inferInstance
  have : Flat q.hom.hom.left := DominantHomFlat.flat_of_isDominant q
  exact ⟨inferInstance,
    DominantHom.surjective_of_rational q (DominantHom.rational_surjective_of_flat q),
    inferInstance⟩

end Langlands.GroupScheme.SchematicImageOver
