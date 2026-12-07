import Langlands.Correspondence.Laumon.SchemeSectionsTransport
import Langlands.Correspondence.Laumon.TraitGenericFibreShift
import Langlands.Tactic.ApplySyntactic
import Langlands.Tactic.ApplyUnchecked

/-! # Cohomology of the geometric generic fibre as morphisms

Degree `n` of the derived sections `RΓ(η̄, D)` of the geometric generic fibre of the origin trait
is identified with morphisms `Lπ^*(Λ[-n]) ⟶ Lp^* D` (`schemeSectionsHomEquiv`). Under this
identification the scalars act by precomposition, the maps induced by morphisms `D ⟶ D'` act by
postcomposition, and the Galois action `traitGenericFibreAction` acts by transport along the
automorphisms of the geometric generic fibre. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

/- The instance choices below make the terms elaborated in this file use the same instances
as the types of the derived pullback, pushforward and section functors that they are compared
with. -/
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid
attribute [local instance 200000] CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology
  CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures
  CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
attribute [local instance 300000] AlgebraicGeometry.ProEtale.sheafMonoidalCategory
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

namespace Langlands.Henniart.Laumon

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section Abstract

/-- For an adjunction `Fπ ⊣ G`, the morphism adjoint to `c ≫ Fτ(ε) ≫ t`, composed through the
adjunction with the adjoint of `v`, is `c ≫ Fτ(v) ≫ t`. -/
theorem homEquiv_symm_homEquiv_comp_homEquiv {C D : Type*} [Category C] [Category D]
    {Fπ : D ⥤ C} {G : C ⥤ D} (Fτ : C ⥤ C) (c : Fπ ⟶ Fπ ⋙ Fτ) (adj : Fπ ⊣ G) {W : D} {Q Q' : C}
    (v : Fπ.obj W ⟶ Q) (t : Fτ.obj Q ⟶ Q') :
    (adj.homEquiv _ _).symm (adj.homEquiv _ _ v ≫
        adj.homEquiv _ _ (c.app (G.obj Q) ≫ Fτ.map (adj.counit.app Q) ≫ t)) =
      (c.app W ≫ Fτ.map v) ≫ t := by
  rw [← Adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply,
    map_homEquiv_comp_comp_counit_comp, Category.assoc]

/-- For an adjunction `F ⊣ G`, composing the adjoint of `v` with `G(m)` corresponds to
composing `v` with `m`. -/
theorem homEquiv_symm_homEquiv_comp_map {C D : Type*} [Category C] [Category D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {W : D} {Q Q' : C} (v : F.obj W ⟶ Q) (m : Q ⟶ Q') :
    (adj.homEquiv _ _).symm (adj.homEquiv _ _ v ≫ G.map m) = v ≫ m := by
  rw [← Adjunction.homEquiv_naturality_right, Equiv.symm_apply_apply]

end Abstract

section Scalars

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {Y : Scheme.{u}}

/-- Under `schemeSectionsHomEquiv`, a scalar `a ∈ Γ Λ` acts by precomposition with `Lπ^*` of the
multiplication by `a` on `Λ[-n]`. -/
theorem schemeSectionsHomEquiv_smul (n : ℤ) (P : DΛ[Λ, Y]) (a : MonObj.Γ Λ)
    (y : schemeSectionsCohomology Λ n P) :
    schemeSectionsHomEquiv Λ n P (a • y) =
      L((toSpecZ Y)^*⟦Λ⟧).map ((shiftFunctor _ (-n)).map
          ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ a).unop.asHom)) ≫
        schemeSectionsHomEquiv Λ n P y := by
  have hy := (specZSectionsAddEquiv Λ n (R((toSpecZ Y)_*⟦Λ⟧).obj P)).surjective y
  obtain ⟨w, hw⟩ := hy
  subst hw
  have h := Langlands.CategoryTheory.rightDerivedCoyonedaSectionsAddEquiv_smul (specZScalars Λ) n a
    (fun t ↦ specZScalars_central Λ a t) w
  refine (congrArg (schemeSectionsHomEquiv Λ n P) h.symm).trans ?_
  refine (schemeSectionsHomEquiv_specZSectionsAddEquiv Λ n P _).trans ?_
  refine (congrArg ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _).symm
    ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv_naturality_left_symm _ w)).trans ?_
  refine ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv_naturality_left_symm
    _ _).trans ?_
  exact congrArg (_ ≫ ·) (schemeSectionsHomEquiv_specZSectionsAddEquiv Λ n P w).symm

/-- Under the inverse of `schemeSectionsHomEquiv`, precomposition with `Lπ^*` of the
multiplication by `a ∈ Γ Λ` on `Λ[-n]` is the multiplication by `a`. -/
theorem schemeSectionsHomEquiv_symm_precomp (n : ℤ) (P : DΛ[Λ, Y]) (a : MonObj.Γ Λ)
    (v : schemeSectionsUnit Λ Y n ⟶ P) :
    (schemeSectionsHomEquiv Λ n P).symm
        (L((toSpecZ Y)^*⟦Λ⟧).map ((shiftFunctor _ (-n)).map
          ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ a).unop.asHom)) ≫ v) =
      a • (schemeSectionsHomEquiv Λ n P).symm v := by
  rw [AddEquiv.symm_apply_eq, schemeSectionsHomEquiv_smul, AddEquiv.apply_symm_apply]

end Scalars

section GenericFibre

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "X" => traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero))
local notation "π" => toSpecZ (traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero)))
local notation "P" => L((traitGeometricGenericPoint k)^*⟦Λ⟧)
local notation "Rπ" => R((π)_*⟦Λ⟧)
set_option quotPrecheck false in
local notation "Sections" => (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
set_option hygiene false in
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ))
local notation "γ[" σ "]" => traitNearbyGenericGalois (𝟙 (endTrait k FourierEnd.zero)) σ
  (strictRingGalois_comp_endStrictRingHom σ)

/-- The defining formula of the Galois action on the geometric generic fibre. -/
private theorem traitGenericFibreAction_eq' (D : DΛ[Λ, η₀])
    (σ : Gal(endGenericClosure k/endField k)) :
    traitGenericFibreAction Λ D σ = (Sections).map
      ((derivedUpperStarLowerStarAdjunction Λ π).homEquiv _ _
        ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ γ[σ])).hom.app ((Rπ).obj ((P).obj D)) ≫
          L((γ[σ])^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ π).counit.app ((P).obj D)) ≫
          (leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ)).inv.app
            D)) := by
  apply_unchecked id with [] using [Eq.refl (traitGenericFibreAction Λ D σ)]

/-- Under `schemeSectionsHomEquiv`, the Galois action on degree `n` of the geometric generic
fibre is the transport along the automorphism `γ_σ` of the geometric generic fibre. -/
theorem schemeSectionsHomEquiv_traitGenericFibreAction (D : DΛ[Λ, η₀]) (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (y : schemeSectionsCohomology Λ n ((P).obj D)) :
    schemeSectionsHomEquiv Λ n ((P).obj D) (((H n).map (traitGenericFibreAction Λ D σ)).hom y) =
      schemeSectionsTransport Λ γ[σ] (traitNearbyGenericGalois_geometricGenericPoint σ) n
        (schemeSectionsHomEquiv Λ n ((P).obj D) y) := by
  refine (congrArg (fun x ↦ schemeSectionsHomEquiv Λ n ((P).obj D) (((H n).map x).hom y))
    (traitGenericFibreAction_eq' Λ D σ)).trans ?_
  refine (schemeSectionsHomEquiv_map Λ n _ y).trans ?_
  apply_syntactic_congr homEquiv_symm_homEquiv_comp_homEquiv L((γ[σ])^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ γ[σ])).hom
    (derivedUpperStarLowerStarAdjunction Λ π) (schemeSectionsHomEquiv Λ n ((P).obj D) y)
    ((leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ)).inv.app D)

/-- Under `schemeSectionsHomEquiv`, the map induced on degree `n` of the geometric generic fibre
by a morphism `e : D ⟶ D'` is the composition with `Lp^*(e)`. -/
theorem schemeSectionsHomEquiv_traitGenericFibreFunctor_map {D D' : DΛ[Λ, η₀]} (e : D ⟶ D')
    (n : ℤ) (y : schemeSectionsCohomology Λ n ((P).obj D)) :
    schemeSectionsHomEquiv Λ n ((P).obj D')
        (((H n).map ((traitGenericFibreFunctor Λ).map e)).hom y) =
      schemeSectionsHomEquiv Λ n ((P).obj D) y ≫ (P).map e := by
  refine (schemeSectionsHomEquiv_map Λ n ((Rπ).map ((P).map e)) y).trans ?_
  exact homEquiv_symm_homEquiv_comp_map (derivedUpperStarLowerStarAdjunction Λ π) _ _

end GenericFibre

end Langlands.Henniart.Laumon
