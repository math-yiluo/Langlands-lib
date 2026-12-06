import Langlands.CategoryTheory.DerivedUnitConeTensorExchangeWithUnit
import Langlands.CategoryTheory.DerivedRestrictScalarsLax
import Langlands.CategoryTheory.PushHomTensorComparison
import Langlands.Correspondence.Laumon.ChartConeTensorExchange
import Langlands.Correspondence.Laumon.SpecializationConeExtendScalars
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPullMate
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PullIsoMonoidal
import Langlands.Correspondence.Laumon.RegularHomComap
import Langlands.Correspondence.Laumon.SpecializationConeRestrictionComp
import Langlands.CategoryTheory.DerivedConeTensorTwistIntertwining
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProjectionMapExtendScalars

/-!
# Tensor comparisons of specialization cone triangles and change of coefficients

Let `a : Λ ⟶ Λ'` be a morphism of commutative condensed rings and let `i : S ⟶ T`, `j : G ⟶ T`
be morphisms of schemes. For each coefficient ring, the cone triangle of the whiskered unit
`i^* ⟶ i^* j_* j^*` (`genUnit`) carries the tensor comparison
`DerivedTensorCone.unitConeTensorHom` `T(K) ⊗ Li^* W ⟶ T(K ⊗ W)`. The cone triangles for `Λ` and
`Λ'` are compared under restriction of scalars by `specializationConeRestriction` and under
derived extension of scalars by `specializationConeExtendScalars`. This module proves that both
comparisons are compatible with the tensor comparisons on third vertices:

* `specializationConeRestriction_tensor_hom₃`, for the derived restriction of scalars with its
  lax monoidal structure `derivedRestrictionLaxMonoidal`;
* `specializationConeExtendScalars_tensor_hom₃`, for the derived extension of scalars with its
  tensor comparisons `derivedExtendScalarsTensorIso` and the pullback comparison
  `derivedUpperStarExtendScalarsIso`.

The first is an instance of `DerivedTensorCone.unitConeTensorHom_exchangeWithUnit_hom₃`; its
hypotheses on complexes are `isDegreewiseTensorator_comap` and `comapUpperStarIso_hom_tensor`,
the tensor compatibility of the commutation of restriction of scalars with pullback. Its inverse
`(comapUpperStarIso a p).inv` is the mate of `(pullIso a p).hom`, which is monoidal, and
`isMonoidal_comapUpperStarIso_hom` passes monoidality to the inverse of that mate,
`(comapUpperStarIso a p).hom`. The second follows from the first by
`pushHomOfComapIso_tensor_comparison`, because the extension comparison on third vertices is the
mate of the inverse restriction isomorphism (`specializationConeExtendScalars_hom₃_eq_pushHom`).

The cone triangles of `genUnit` are motivated by the specialization triangle of a scheme over a
henselian trait, SGA 7 XIII (2.1.2.4), p. 100, whose third vertex is the complex of vanishing
cycles. The compatibilities proved here are not stated in the literature.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone Langlands.DerivedTensorCone

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]


/-- The lax monoidal structure of the derived restriction of scalars `D(comap)` on the modules of
a scheme: `DerivedTensorCone.derivedComapLaxMonoidal`, for the commutativity of the coefficient
rings with respect to the symmetric braiding of sheaves. -/
@[instance_reducible]
def derivedRestrictionLaxMonoidal (Z : Scheme.{u}) :
    (Mod.comap (coefficientMap a Z) : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ' Z) ⥤ CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z)).mapDerivedCategory.LaxMonoidal :=
  @derivedComapLaxMonoidal _ _ _ _ _ _ _ _ _ _ _ _ _
    (isCommMonObj_condensedRingObj_symmetric Λ Z) (isCommMonObj_condensedRingObj_symmetric Λ' Z)
    (coefficientMap a Z) _

section Pullback

variable {U V : Scheme.{u}} (p : U ⟶ V)

/-- Restriction of scalars on modules of a scheme: its tensorator on cochain complexes, the
canonical lax structure `chainTensor`, is built degreewise. -/
theorem isDegreewiseTensorator_comap (Z : Scheme.{u}) :
    letI := Mod.comapLaxMonoidal (coefficientMap a Z)
    letI := Functor.LaxComplex.mapCochainComplexLax
      (Mod.comap (coefficientMap a Z) : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
        (condensedRingObj Λ' Z) ⥤ CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
        (condensedRingObj Λ Z))
    IsDegreewiseTensorator
      (Mod.comap (coefficientMap a Z) : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
        (condensedRingObj Λ' Z) ⥤ CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
        (condensedRingObj Λ Z)) := by
  let := Mod.comapLaxMonoidal (coefficientMap a Z)
  intro K L p q n h
  exact Functor.LaxComplex.ιTensorObj_chainTensor_f _ K L p q n h


set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
/-- The commutation `p^*_Λ' ⋙ Res ≅ Res ⋙ p^*_Λ` of restriction of scalars with pullback is a
monoidal natural transformation: its inverse is the mate of the monoidal transformation
`(pullIso a p).hom` along the monoidal adjunctions `Ext ⊣ Res`, hence monoidal, and monoidality
passes to the inverse of that mate. -/
theorem isMonoidal_comapUpperStarIso_hom :
    letI := Mod.comapLaxMonoidal (coefficientMap a U)
    letI := Mod.comapLaxMonoidal (coefficientMap a V)
    NatTrans.IsMonoidal (comapUpperStarIso a p).hom := by
  let := Mod.comapLaxMonoidal (coefficientMap a U)
  let := Mod.comapLaxMonoidal (coefficientMap a V)
  let := Mod.extendScalarsMonoidal (coefficientMap a U)
  let := Mod.extendScalarsMonoidal (coefficientMap a V)
  have : (Mod.extendRestrictAdjunction (coefficientMap a U)).IsMonoidal :=
    Mod.isMonoidal_extendRestrictAdjunction (coefficientMap a U)
  have : (Mod.extendRestrictAdjunction (coefficientMap a V)).IsMonoidal :=
    Mod.isMonoidal_extendRestrictAdjunction (coefficientMap a V)
  have : NatTrans.IsMonoidal (pullIso a p).hom := isMonoidal_pullIso_hom a p
  have h : NatTrans.IsMonoidal (comapUpperStarIso a p).inv := by
    rw [← mateEquiv_pullIso_hom]
    unfold mateEquiv
    dsimp only [Equiv.coe_fn_mk]
    infer_instance
  have h' : NatTrans.IsMonoidal (comapUpperStarIso a p).symm.hom := h
  exact inferInstanceAs (NatTrans.IsMonoidal (comapUpperStarIso a p).symm.inv)

/-- The tensor compatibility of `comapUpperStarIso a p`, in the form used by the exchange of
tensor comparisons. -/
theorem comapUpperStarIso_hom_tensor
    (A B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology V) Ab.{u + 1}) (condensedRingObj Λ' V)) :
    letI := Mod.comapLaxMonoidal (coefficientMap a U)
    letI := Mod.comapLaxMonoidal (coefficientMap a V)
    Functor.LaxMonoidal.μ (Mod.comap (coefficientMap a U)) ((p)^*⟦Λ'⟧.obj A) ((p)^*⟦Λ'⟧.obj B) ≫
        (Mod.comap (coefficientMap a U)).map (Functor.LaxMonoidal.μ (p)^*⟦Λ'⟧ A B) ≫
        (comapUpperStarIso a p).hom.app (A ⊗ B) =
      ((comapUpperStarIso a p).hom.app A ⊗ₘ (comapUpperStarIso a p).hom.app B) ≫
        Functor.LaxMonoidal.μ (p)^*⟦Λ⟧ ((Mod.comap (coefficientMap a V)).obj A)
          ((Mod.comap (coefficientMap a V)).obj B) ≫
        (p)^*⟦Λ⟧.map (Functor.LaxMonoidal.μ (Mod.comap (coefficientMap a V)) A B) := by
  let := Mod.comapLaxMonoidal (coefficientMap a U)
  let := Mod.comapLaxMonoidal (coefficientMap a V)
  have h := (isMonoidal_comapUpperStarIso_hom a p).tensor A B
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Category.assoc] at h
  exact h

end Pullback




section Cones

variable {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T)

set_option maxHeartbeats 1000000 in
/-- **Restriction of scalars and the tensor comparisons of specialization cone triangles.** On
third vertices, the exchange `specializationConeRestriction` carries the tensor comparison
`unitConeTensorHom` for the coefficients `Λ'` at `(X, Y)` to the tensor comparison for `Λ` at the
restrictions of `X` and `Y`, with the pullback comparison `restrictionUpperStarIso` on the second
factor and the tensorator of the derived restriction of scalars. -/
theorem specializationConeRestriction_tensor_hom₃
    (X Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ' T))) :
    letI := derivedRestrictionLaxMonoidal a S
    letI := derivedRestrictionLaxMonoidal a T
    Functor.LaxMonoidal.μ D(Mod.comap (coefficientMap a S))
        ((derivedConeTriangle (genUnit Λ' i j)).obj X).obj₃ (L((i)^*⟦Λ'⟧).obj Y) ≫
      D(Mod.comap (coefficientMap a S)).map (((unitConeTensorHom (upperStarLowerStarAdjunction Λ' j)
        (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)).app X).app Y).hom₃ ≫
      ((specializationConeRestriction a i j).app (X ⊗ Y)).hom₃ =
    (((specializationConeRestriction a i j).app X).hom₃ ⊗ₘ
        (restrictionUpperStarIso a i).hom.app Y) ≫
      (((unitConeTensorHom (upperStarLowerStarAdjunction Λ j)
        (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)).app
          (D(Mod.comap (coefficientMap a T)).obj X)).app
          (D(Mod.comap (coefficientMap a T)).obj Y)).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ i j)).map
        (Functor.LaxMonoidal.μ D(Mod.comap (coefficientMap a T)) X Y)).hom₃ := by
  let := Mod.comapLaxMonoidal (coefficientMap a S)
  let := Mod.comapLaxMonoidal (coefficientMap a T)
  let := Mod.comapLaxMonoidal (coefficientMap a G)
  let := Functor.LaxComplex.mapCochainComplexLax
    (Mod.comap (coefficientMap a S) : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ' S) ⥤
      CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ S))
  let := Functor.LaxComplex.mapCochainComplexLax
    (Mod.comap (coefficientMap a T) : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ' T) ⥤
      CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))
  let := Functor.LaxComplex.mapCochainComplexLax
    (Mod.comap (coefficientMap a G) : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology G) Ab.{u + 1}) (condensedRingObj Λ' G) ⥤
      CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology G) Ab.{u + 1}) (condensedRingObj Λ G))
  let := derivedRestrictionLaxMonoidal a S
  let := derivedRestrictionLaxMonoidal a T
  refine unitConeTensorHom_exchangeWithUnit_hom₃ (upperStarLowerStarAdjunction Λ' j)
    (upperStarLowerStarAdjunction Λ j) (comapUpperStarIso a i).hom (comapUpperStarIso a j).symm
    (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit) (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors (restrictionUpperStarIso a i).hom
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ X Y
  · exact isDegreewiseTensorator_comap a S
  · exact isDegreewiseTensorator_upperStar Λ' i
  · exact isDegreewiseTensorator_upperStar Λ i
  · exact isDegreewiseTensorator_comap a T
  · exact isDegreewiseTensorator_comap a G
  · exact isDegreewiseTensorator_upperStar Λ' j
  · exact isDegreewiseTensorator_upperStar Λ j
  · intro A B
    exact comapUpperStarIso_hom_tensor a i A B
  · intro A B
    exact comapUpperStarIso_hom_tensor a j A B
  · intro A B
    exact @derivedComapLaxMonoidal_μ_Q _ _ _ _ _ _ _ _ _ _ _ _ _
      (isCommMonObj_condensedRingObj_symmetric Λ S) (isCommMonObj_condensedRingObj_symmetric Λ' S)
      (coefficientMap a S) _ A B
  · intro A B
    exact @derivedComapLaxMonoidal_μ_Q _ _ _ _ _ _ _ _ _ _ _ _ _
      (isCommMonObj_condensedRingObj_symmetric Λ T) (isCommMonObj_condensedRingObj_symmetric Λ' T)
      (coefficientMap a T) _ A B
  · intro P
    exact fstRealization_restrictionUpperStarIso a i P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- **Extension of scalars and the tensor comparisons of specialization cone triangles.** On
third vertices, the comparison `specializationConeExtendScalars` of the cone triangles under the
derived extension of scalars `T = L(Ext)` is compatible with the tensor comparisons
`unitConeTensorHom` for `Λ` and `Λ'`: with the tensor comparisons `derivedExtendScalarsTensorIso`
of `T` and the pullback comparison `derivedUpperStarExtendScalarsIso` on the second factor. -/
theorem specializationConeExtendScalars_tensor_hom₃ [WeaklyEtale j]
    (K W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T))) :
    L(Mod.extendScalars (coefficientMap a S)).map
        (((unitConeTensorHom (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)).app K).app W).hom₃ ≫
      ((specializationConeExtendScalars a i j).app (K ⊗ W)).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ' i j)).map
        (((derivedExtendScalarsTensorIso a T).hom.app K).app W)).hom₃ =
    ((derivedExtendScalarsTensorIso a S).hom.app
        ((derivedConeTriangle (genUnit Λ i j)).obj K).obj₃).app (L((i)^*⟦Λ⟧).obj W) ≫
      (((specializationConeExtendScalars a i j).app K).hom₃ ⊗ₘ
        (derivedUpperStarExtendScalarsIso a i).hom.app W) ≫
      (((unitConeTensorHom (upperStarLowerStarAdjunction Λ' j)
        (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)).app
          (L(Mod.extendScalars (coefficientMap a T)).obj K)).app
          (L(Mod.extendScalars (coefficientMap a T)).obj W)).hom₃ := by
  let adjT := coefficientAdjunction a T
  let adjS := coefficientAdjunction a S
  let := Mod.extendScalarsMonoidal (coefficientMap a T)
  let := Mod.extendScalarsMonoidal (coefficientMap a S)
  let := (Mod.extendScalars (coefficientMap a T)).leftDerivedFunctorMonoidal
  let := (Mod.extendScalars (coefficientMap a S)).leftDerivedFunctorMonoidal
  let := derivedRestrictionLaxMonoidal a T
  let := derivedRestrictionLaxMonoidal a S
  have hm := mateEquiv_derivedUpperStarExtendScalarsIso_hom a i
  rw [← Iso.symm_inv (derivedComapLeftDerivedUpperStarIso a i), ← restrictionUpperStarIso_eq] at hm
  have hx := NatTrans.congr_app (((mateEquiv adjT adjS).symm_apply_eq).2 hm.symm) W
  rw [specializationConeExtendScalars_hom₃_eq_pushHom, specializationConeExtendScalars_hom₃_eq_pushHom,
    ← hx]
  exact pushHomOfComapIso_tensor_comparison adjT adjS (specializationConeThirdRestrictionIso i j a)
    (restrictionUpperStarIso a i) (fun X Y => rfl) (fun X Y => rfl) _ _
    (fun f g => tensorComparison_hom₃_naturality _ f g)
    (fun X Y => specializationConeRestriction_tensor_hom₃ a i j X Y) K W

end Cones

end Langlands.Henniart.Laumon
