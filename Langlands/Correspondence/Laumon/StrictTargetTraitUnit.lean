import Langlands.Correspondence.Laumon.StrictTargetTraitStrictlyHenselian
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianSections
import WeilConjectures.TraceFormula.Specialization.NearbySmoothUnit
import WeilConjectures.TraceFormula.Specialization.ResidueConstantThickOrigin
import WeilConjectures.Tactic.ExactModProofs

/-!
# The specialization unit of the strict target trait

With finite coefficients `T`, the specialization unit `Λ ⟶ Li^* Rj_* Λ` of the strict target
trait `strictTargetTrait k` is an isomorphism, for every field `k`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Iso

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The derived pullback along an isomorphism of schemes is an equivalence, with inverse the
derived pullback along the inverse. -/
def leftDerivedUpperStarEquivalenceOfIsIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] :
    DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)) ≌
      DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)) :=
  CategoryTheory.Equivalence.mk L((g)^*⟦Λ⟧) L((inv g)^*⟦Λ⟧)
    ((leftDerivedUpperStarId Λ Y).symm ≪≫ leftDerivedUpperStarCompOfEq Λ (IsIso.inv_hom_id g))
    ((leftDerivedUpperStarCompOfEq Λ (IsIso.hom_inv_id g)).symm ≪≫ leftDerivedUpperStarId Λ X)

/-- For an isomorphism `g` of schemes, the unit of `Lg^* ⊣ Rg_*` is an isomorphism. -/
theorem isIso_derivedUpperStarLowerStarAdjunction_unit_of_isIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsIso g] : IsIso (derivedUpperStarLowerStarAdjunction Λ g).unit := by
  have : L((g)^*⟦Λ⟧).IsEquivalence :=
    (leftDerivedUpperStarEquivalenceOfIsIso Λ g).isEquivalence_functor
  exact (derivedUpperStarLowerStarAdjunction Λ g).unit_isIso_of_L_fully_faithful

/-- The specialization unit of the model `Spec κ` with both points the identity of `κ` is an
isomorphism: its inclusion of the generic point is an isomorphism. -/
theorem isIso_unit_ofTrait_id (κ : Type u) [CommRing κ] :
    IsIso ((NearbyCyclesModel.ofTrait (RingHom.id κ) (RingHom.id κ)).unit Λ) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id κ))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    infer_instance
  have := isIso_derivedUpperStarLowerStarAdjunction_unit_of_isIso Λ
    (Spec.map (CommRingCat.ofHom (RingHom.id κ)))
  have hu : IsIso ((derivedUpperStarLowerStarAdjunction Λ
      (Spec.map (CommRingCat.ofHom (RingHom.id κ)))).unit.app (𝟙_ _)) :=
    NatIso.isIso_app_of_isIso _ _
  rw [NearbyCyclesModel.unit]
  refine IsIso.comp_isIso' inferInstance ?_
  apply Functor.map_isIso

end Iso

section Unit

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

variable {R Ω κ κ₀ : Type u} [CommRing R] [IsStrictlyHenselianLocalRing R] [Field Ω]
  [IsSepClosed Ω] [Field κ₀] [IsSepClosed κ₀]

/-- **The specialization unit of a strictly henselian trait with separably closed constants is
invertible**, with finite coefficients `T`. Let `R` be a strictly henselian local ring with a map
`a : R ⟶ Ω` to a separably closed field, a map `b : R ⟶ κ` to a field with kernel the maximal
ideal, and a map `e : κ₀ ⟶ R` from a separably closed field. The map `e` is a morphism of models
from `Spec R` to the model `Spec κ₀` of the field `κ₀`, with both points the identity; the
specialization unit of the latter is invertible, and the pullback exchange of the morphism is
invertible at the unit (`NearbyCyclesModel.isIso_pullbackExchange_ofTraitHom_app`). -/
theorem isIso_unit_ofTrait_of_isSepClosed [Field κ] (a : R →+* Ω) (b : R →+* κ)
    (hb : RingHom.ker b = IsLocalRing.maximalIdeal R) (e : κ₀ →+* R) :
    IsIso ((NearbyCyclesModel.ofTrait a b).unit (Profinite.continuousMapRingObj T)) := by
  have : IsStrictlyHenselianLocalRing κ₀ := IsStrictlyHenselianLocalRing.of_isSepClosed κ₀
  have hN := isIso_unit_ofTrait_id (Profinite.continuousMapRingObj T) κ₀
  have hL := ObjectProperty.prop_of_iso _
    ((finiteCoefficientDerivedEquivalence _ T).functor.mapIso
      (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T) (𝟙 (Spec (.of κ₀)))))
    (plusEtaleOrigin_leftDerivedUpperStar_obj_unit T (𝟙 (Spec (.of κ₀))))
  have h := NearbyCyclesModel.isIso_pullbackExchange_ofTraitHom_app T
    (RingHom.id κ₀) (RingHom.id κ₀) a b e (a.comp e) (b.comp e) (RingHom.comp_id _)
    (RingHom.comp_id _) hb _ hL
  exact @NearbyCyclesModel.Hom.isIso_unit_of_isIso_pullbackExchange_app _ _ _ _ _ _ _ _ _ _ _ _
    (by exact_mod_proofs hN) h

/-- **The specialization unit of the strict target trait is invertible**, with finite coefficients
`T`, for every field `k`: the strict end ring is strictly henselian, its residue map has kernel the
maximal ideal, and it contains the separably closed field of geometric constants. -/
theorem isIso_unit_strictTargetTrait (k : Type u) [Field k] :
    IsIso ((strictTargetTrait k).unit (Profinite.continuousMapRingObj T)) := by
  have hb : RingHom.ker (strictResidue k) = IsLocalRing.maximalIdeal (endStrictRing k) :=
    Ideal.mk_ker.trans (maximalIdeal_endStrictRing k).symm
  have := isSepClosed_endConstants k
  have : IsSepClosed (endGenericClosure k) := IsSepClosure.sep_closed (endField k)
  let _ := Ideal.Quotient.field (strictMaximalIdeal k)
  exact isIso_unit_ofTrait_of_isSepClosed T (strictGenericHom k) (strictResidue k) hb
    (strictConstantsHom k)

end Unit

end Langlands.Henniart.Laumon
