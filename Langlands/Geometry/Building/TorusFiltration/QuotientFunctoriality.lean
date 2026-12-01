import Langlands.Geometry.Building.TorusFiltration.MoyPrasad

/-! # Functoriality of the minimal congruent quotients -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F

variable {T U V : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffine T.X.left] [IsAffine U.X.left] [IsAffine V.X.left]
  (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (hV : IsTorus V.toGrp)

/-- The identity of a torus induces the identity on the minimal congruent point quotient. -/
@[simp] theorem minimalCongruentQuotientMap_id (r s : ℝ≥0) :
    minimalCongruentQuotientMap F hT hT (𝟙 T) r s = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine congrArg QuotientGroup.mk (Subtype.ext ?_)
  change x.val ≫ (𝟙 T.toGrp : T.toGrp ⟶ T.toGrp).hom.hom = x.val
  simp only [Grp.id_hom_hom, Category.comp_id]

/-- The maps on minimal congruent point quotients preserve composition. -/
theorem minimalCongruentQuotientMap_comp (f : T ⟶ U) (g : U ⟶ V) (r s : ℝ≥0) :
    minimalCongruentQuotientMap F hT hV (f ≫ g) r s =
      (minimalCongruentQuotientMap F hU hV g r s).comp
        (minimalCongruentQuotientMap F hT hU f r s) := by
  apply MonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact congrArg QuotientGroup.mk (Subtype.ext (comp_groupHom_comp x.val f g))

/-- The identity of a torus induces the identity on the minimal congruent Lie quotient. -/
@[simp] theorem minimalCongruentLieQuotientMap_id (r s : ℝ≥0) :
    minimalCongruentLieQuotientMap F hT hT (𝟙 T) r s = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact congrArg Submodule.Quotient.mk (Subtype.ext (GenericLie.map_id O x.val))

/-- The maps on minimal congruent Lie quotients preserve composition. -/
theorem minimalCongruentLieQuotientMap_comp (f : T ⟶ U) (g : U ⟶ V) (r s : ℝ≥0) :
    minimalCongruentLieQuotientMap F hT hV (f ≫ g) r s =
      (minimalCongruentLieQuotientMap F hU hV g r s).comp
        (minimalCongruentLieQuotientMap F hT hU f r s) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (GenericLie.map_comp O (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom g) x.val))

/-- An isomorphism of tori induces a multiplicative equivalence on point quotients. -/
def minimalCongruentQuotientEquiv (e : T ≅ U) (r s : ℝ≥0) :
    minimalCongruentQuotient F T hT r s ≃* minimalCongruentQuotient F U hU r s where
  toFun := minimalCongruentQuotientMap F hT hU e.hom r s
  invFun := minimalCongruentQuotientMap F hU hT e.inv r s
  left_inv x := by
    change ((minimalCongruentQuotientMap F hU hT e.inv r s).comp
      (minimalCongruentQuotientMap F hT hU e.hom r s)) x = x
    simp only [← minimalCongruentQuotientMap_comp, e.hom_inv_id,
      minimalCongruentQuotientMap_id, MonoidHom.id_apply]
  right_inv x := by
    change ((minimalCongruentQuotientMap F hT hU e.hom r s).comp
      (minimalCongruentQuotientMap F hU hT e.inv r s)) x = x
    simp only [← minimalCongruentQuotientMap_comp, e.inv_hom_id,
      minimalCongruentQuotientMap_id, MonoidHom.id_apply]
  map_mul' := map_mul _

/-- The point quotient equivalence acts by the quotient map of the given isomorphism. -/
@[simp] theorem minimalCongruentQuotientEquiv_apply (e : T ≅ U) (r s : ℝ≥0)
    (q : minimalCongruentQuotient F T hT r s) :
    minimalCongruentQuotientEquiv F hT hU e r s q =
      minimalCongruentQuotientMap F hT hU e.hom r s q := rfl

/-- An isomorphism of tori induces a linear equivalence on Lie quotients. -/
def minimalCongruentLieQuotientEquiv (e : T ≅ U) (r s : ℝ≥0) :
    minimalCongruentLieQuotient F T hT r s ≃ₗ[O] minimalCongruentLieQuotient F U hU r s :=
  LinearEquiv.ofLinearMap (minimalCongruentLieQuotientMap F hT hU e.hom r s)
    (minimalCongruentLieQuotientMap F hU hT e.inv r s)
    (by rw [← minimalCongruentLieQuotientMap_comp, e.inv_hom_id, minimalCongruentLieQuotientMap_id])
    (by rw [← minimalCongruentLieQuotientMap_comp, e.hom_inv_id, minimalCongruentLieQuotientMap_id])

/-- The Lie quotient equivalence acts by the quotient map of the differential. -/
@[simp] theorem minimalCongruentLieQuotientEquiv_apply (e : T ≅ U) (r s : ℝ≥0)
    (q : minimalCongruentLieQuotient F T hT r s) :
    minimalCongruentLieQuotientEquiv F hT hU e r s q =
      minimalCongruentLieQuotientMap F hT hU e.hom r s q := rfl

end Langlands.Geometry.Building
