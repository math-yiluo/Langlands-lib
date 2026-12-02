import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceLift
import Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint
import WeilConjectures.WeilSheaf.CondensedModelBoundedConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.ClosedUpperShriek
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.ClosedImmersion
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.WeaklyEtaleBaseChange

/-! # The Frobenius sequence under pushforward along a closed immersion

For a commutative condensed ring `Λ`, a morphism `t : X₀ ⟶ Spec k` to a finite field and a
closed immersion `i : Z ⟶ X₀`, `frobeniusSequence_lowerStar_of_isClosedImmersion` transfers the
property `Langlands.IsoAlgebra.frobeniusSequence` from a module object `N` on `Z`, along
`i ≫ t`, to `i_* N`, along `t`. It assumes that `i_*` and the pushforward along the base change
`ī : Z̄ ⟶ X̄` to the geometric fibres preserve finite colimits.

The proof applies `Langlands.IsoAlgebra.frobeniusSequence_map_of_lift` to `i^* ⊣ i_*` and
`ī^* ⊣ ī_*`, using results of weil-conjectures:

* the Frobenius exchange isomorphisms of `ī_*` and `ī^*` and their mate relation;
* the Frobenius compatibility of the pullback comparison around the base change square
  (`AlgebraicGeometry.ProEtale.CondensedRing.upperStarWeilCompatible`);
* weakly étale base change `p^* i_* ≅ ī_* q^*`;
* the counit isomorphism of `i^* ⊣ i_*` for closed immersions.

The acyclicity transfers along `ī_*`, which preserves injective objects
(`Langlands.IsoAlgebra.rightAcyclic_map_of_iso`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X₀ Z : Scheme.{u}} (t : X₀ ⟶ Spec (.of k)) (i : Z ⟶ X₀)
  [IsClosedImmersion i]

/-- For a closed immersion `i : Z ⟶ X₀`, the unit of `ī^* ⊣ ī_*` along the base change
`ī : Z̄ ⟶ X̄` to the geometric fibres is an isomorphism at `p^* (i_* N)`. -/
lemma isIso_unit_upperStar_lowerStar_geometricFiberMap
    (N : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z)) :
    IsIso ((upperStarLowerStarAdjunction Λ (Scheme.Hom.geometricFiberMap i
      (rfl : i ≫ t = i ≫ t))).unit.app
        ((t.geometricFiberProj)^*⟦Λ⟧.obj ((i)_*⟦Λ⟧.obj N))) := by
  have hsq := (Scheme.Hom.isPullback_geometricFiberMap i (rfl : i ≫ t = i ≫ t)).flip
  have := isIso_lowerStarBaseChange_of_isPullback Λ hsq
  let φ := asIso ((lowerStarBaseChange Λ hsq.toCommSq).app N)
  let adjJ := upperStarLowerStarAdjunction Λ (Scheme.Hom.geometricFiberMap i
    (rfl : i ≫ t = i ≫ t))
  let M := ((i ≫ t).geometricFiberProj)^*⟦Λ⟧.obj N
  have h₁ : IsIso (adjJ.unit.app ((Scheme.Hom.geometricFiberMap i rfl)_*⟦Λ⟧.obj M)) := by
    have h := adjJ.right_triangle_components M
    have : IsIso (adjJ.unit.app ((Scheme.Hom.geometricFiberMap i rfl)_*⟦Λ⟧.obj M) ≫
        (Scheme.Hom.geometricFiberMap i rfl)_*⟦Λ⟧.map (adjJ.counit.app M)) := by
      rw [h]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ ((Scheme.Hom.geometricFiberMap i rfl)_*⟦Λ⟧.map
      (adjJ.counit.app M))
  exact (NatTrans.isIso_app_iff_of_iso adjJ.unit φ).2 h₁

/-- **The Frobenius sequence under closed pushforward**, for a commutative condensed ring `Λ`:
if `i_*` and the pushforward along the base change `ī : Z̄ ⟶ X̄` are exact, then
`IsoAlgebra.frobeniusSequence` passes from `N` along `Z ⟶ X₀ ⟶ Spec k` to `i_* N` along
`X₀ ⟶ Spec k`. -/
theorem frobeniusSequence_lowerStar_of_isClosedImmersion
    [PreservesFiniteColimits (i)_*⟦Λ⟧]
    [PreservesFiniteColimits (Scheme.Hom.geometricFiberMap i (rfl : i ≫ t = i ≫ t))_*⟦Λ⟧]
    (N : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z))
    (h : IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ (i ≫ t))
      (upperStarLowerStarAdjunction Λ (i ≫ t).geometricFiberProj) N) :
    IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ t)
      (upperStarLowerStarAdjunction Λ t.geometricFiberProj) ((i)_*⟦Λ⟧.obj N) := by
  have : PreservesLimitsOfSize.{0, 0} (i)_*⟦Λ⟧ :=
    (upperStarLowerStarAdjunction Λ i).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0}
      (Scheme.Hom.geometricFiberMap i (rfl : i ≫ t = i ≫ t))_*⟦Λ⟧ :=
    (upperStarLowerStarAdjunction Λ _).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} (t.geometricFiberProj)_*⟦Λ⟧ :=
    (upperStarLowerStarAdjunction Λ _).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} ((i ≫ t).geometricFiberProj)_*⟦Λ⟧ :=
    (upperStarLowerStarAdjunction Λ _).rightAdjoint_preservesLimits
  refine IsoAlgebra.frobeniusSequence_map_of_lift
    (upperStarLowerStarAdjunction Λ t.geometricFiberProj)
    (upperStarLowerStarAdjunction Λ (i ≫ t).geometricFiberProj)
    (upperStarLowerStarAdjunction Λ i)
    (upperStarLowerStarAdjunction Λ (Scheme.Hom.geometricFiberMap i rfl))
    (lowerStarGeometricFiberMapCompFrobeniusIso Λ i rfl)
    (Endofunctor.IsoAlgebra.mateEquiv_leftMateIso_inv _ _)
    (upperStarWeilCompatible Λ i rfl) N
    (isIso_unit_upperStar_lowerStar_geometricFiberMap Λ t i N) inferInstance ?_ h
  intro hY
  have hsq := Scheme.Hom.isPullback_geometricFiberMap i (rfl : i ≫ t = i ≫ t)
  have := isIso_lowerStarBaseChange_of_isPullback Λ hsq.flip
  let β : (Scheme.Hom.geometricFiberMap i rfl)_*⟦Λ⟧ ⋙ (t.geometricFiberProj)_*⟦Λ⟧ ≅
      ((i ≫ t).geometricFiberProj)_*⟦Λ⟧ ⋙ (i)_*⟦Λ⟧ :=
    lowerStarComp Λ _ _ ≪≫ lowerStarCongr Λ hsq.w ≪≫ (lowerStarComp Λ _ _).symm
  have hinj : ∀ (I : Mod (Sheaf (Scheme.ProEt.topology (i ≫ t).geometricFiber) Ab.{u + 1})
      (condensedRingObj Λ (i ≫ t).geometricFiber)) [Injective I],
      (t.geometricFiberProj)_*⟦Λ⟧.rightAcyclic
        ((Scheme.Hom.geometricFiberMap i rfl)_*⟦Λ⟧.obj I) := fun I _ ↦ by
    have := Injective.injective_of_adjoint
      (upperStarLowerStarAdjunction Λ (Scheme.Hom.geometricFiberMap i rfl)) I
    exact Functor.rightAcyclic_of_injective _
  have hb := IsoAlgebra.rightAcyclic_map_of_iso (t.geometricFiberProj)_*⟦Λ⟧
    ((i ≫ t).geometricFiberProj)_*⟦Λ⟧ (i)_*⟦Λ⟧
    (Scheme.Hom.geometricFiberMap i rfl)_*⟦Λ⟧ β hinj hY
  exact (t.geometricFiberProj)_*⟦Λ⟧.rightAcyclic.prop_of_iso
    (asIso ((lowerStarBaseChange Λ hsq.flip.toCommSq).app N)).symm hb

end Langlands.Henniart.Laumon
