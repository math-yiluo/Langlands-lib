import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleClosedPushforward
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerStarComp
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.BaseChange

/-!
# Restriction of the counit to a closed section

A complex with zero restriction to the open complement of a closed section is a
closed direct image. The counit for the projection becomes invertible on the section.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Derived pullback along an isomorphism of schemes is an equivalence. -/
theorem isEquivalence_leftDerivedUpperStar_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    L((f)^*⟦Λ⟧).IsEquivalence :=
  Functor.isEquivalence_of_iso (leftDerivedUpperStarIsoMapDerivedCategory Λ f).symm

/-- If `C` is supported on the closed complement `i` of the quasi-compact open `j` and `i ≫ f`
is an isomorphism, then the stalk restriction `Li^* Lf^* Rf_* C ⟶ Li^* C` is invertible. -/
theorem isIso_closedSupport_counit {X Y U Z : Scheme.{u}} (f : X ⟶ Y)
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIso (i ≫ f)] (hij : IsCompl (Set.range i.base) (Set.range j.base))
    {C : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (hC : IsZero (L((j)^*⟦Λ⟧).obj C)) :
    IsIso (L((i)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ f).counit.app C)) := by
  let af := derivedUpperStarLowerStarAdjunction Λ f
  let ai := derivedUpperStarLowerStarAdjunction Λ i
  let A := L((i)^*⟦Λ⟧).obj C
  have := isEquivalence_leftDerivedUpperStar_of_isIso Λ (i ≫ f)
  have : R((i ≫ f)_*⟦Λ⟧).IsEquivalence :=
    (derivedUpperStarLowerStarAdjunction Λ (i ≫ f)).isEquivalence_right_of_isEquivalence_left
  have : (R((i)_*⟦Λ⟧) ⋙ R((f)_*⟦Λ⟧)).IsEquivalence :=
    Functor.isEquivalence_of_iso (rightDerivedLowerStarComp Λ i f).symm
  have : IsIso ((af.comp ai).counit) := inferInstance
  have hcomp : IsIso ((af.comp ai).counit.app A) := inferInstance
  rw [Adjunction.comp_counit_app] at hcomp
  have : IsIso (L((i)^*⟦Λ⟧).map (af.counit.app (R((i)_*⟦Λ⟧).obj A))) :=
    IsIso.of_isIso_comp_right _ (ai.counit.app A)
  let u := ai.unit.app C
  have : IsIso u := isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isZero Λ j i hij hC
  have hw := L((i)^*⟦Λ⟧).congr_map (af.counit.naturality u)
  simp only [Functor.map_comp, Functor.id_obj, Functor.id_map, Functor.comp_obj,
    Functor.comp_map] at hw
  exact IsIso.of_isIso_fac_right (hh := by infer_instance) hw.symm

end Langlands.Henniart.Laumon
