module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarAmplitude

/-! # Pointwise direct image bounds and exact extension of scalars -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory.TStructure
open AlgebraicGeometry.ProEtale.CondensedRing AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Functor CategoryTheory.Obj ZeroObject

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

namespace Langlands.Geometry.Perverse

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (α : Λ ⟶ Λ') [IsMonHom α]
variable [∀ W : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (ProEtale.coefficientMap α W))]
variable {X Y T : Scheme.{u}}

-- Supply the canonical module structures locally, as in NativeProperScalarMateData.
section
variable (W : Scheme.{u}) (R : Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) [MonObj R] [h : IsCommMonObj R]

local instance scalarClosed : MonoidalClosed (Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) R) :=
  @Mod.monoidalClosed _ _ _ _ _ _ _ R _ h

local instance scalarSymmetric : SymmetricCategory (Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) R) :=
  @Mod.symmetricCategory _ _ _ _ _ _ _ R _ h

local instance scalarFlat : Abelian.HasFunctorialFlatResolution
    (Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) R) :=
  @Mod.hasFunctorialFlatResolution _ _ _ _ _ _ _ R _ h _

end

attribute [local instance] scalarClosed scalarSymmetric scalarFlat

omit [IsCommMonObj Λ'] in
/-- A bounded constructible model can be truncated to the same upper bound
as its scalar extension. -/
private theorem truncateModel (K : ProEtale.BoundedConstructible (ProEtale.condensedRingObj Λ Y))
    (N : ProEtale.BoundedConstructible (ProEtale.condensedRingObj Λ' Y))
    (e : (Mod.extendScalars (ProEtale.coefficientMap α Y)).leftDerivedFunctor.obj K.obj ≅ N.obj)
    (b : ℤ) (hb : N.obj.IsLE b) :
    ∃ M : ProEtale.BoundedConstructible (ProEtale.condensedRingObj Λ Y), M.obj.IsLE b ∧
      Nonempty ((Mod.extendScalars (ProEtale.coefficientMap α Y)).leftDerivedFunctor.obj M.obj ≅ N.obj) := by
  let P := ProEtale.IsConstructibleModuleObject (ProEtale.condensedRingObj Λ Y)
  have : ObjectProperty.IsClosedUnderIsomorphisms P := ⟨fun e h ↦ h.of_iso e⟩
  have : ObjectProperty.ContainsZero P :=
    ⟨0, isZero_zero _, ProEtale.isConstructibleModuleObject_of_isZero _ (isZero_zero _)⟩
  have hK : DerivedCategory.homologyProperty P K.obj := K.property.2
  obtain ⟨m, hm⟩ := K.property.1.1
  have hM : ProEtale.boundedConstructible (ProEtale.condensedRingObj Λ Y) ((t.truncLE b).obj K.obj) :=
    ⟨⟨⟨m, inferInstance⟩, ⟨b, inferInstance⟩⟩, DerivedCategory.homologyProperty_truncLE hK b⟩
  let F := Mod.extendScalars (ProEtale.coefficientMap α Y)
  refine ⟨⟨_, hM⟩, inferInstanceAs (t.IsLE ((t.truncLE b).obj K.obj) b), ⟨?_⟩⟩
  exact F.leftDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
    (F.mapDerivedCategoryTruncLEIso b).app K.obj ≪≫
    (t.truncLE b).mapIso (F.leftDerivedFunctorIsoMapDerivedCategory.symm.app K.obj ≪≫ e) ≪≫
    asIso ((t.truncLEι b).app N.obj)

/-- Pass a bound for `s^* Rf_*` through exact change of coefficients when
scalar extension commutes with direct image on bounded below objects. -/
theorem isLE_pull_push_of_extendScalars (f : Y ⟶ X) (s : T ⟶ X) (b c : ℤ)
    (hpush : ∀ (M : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (ProEtale.condensedRingObj Λ Y))) (m : ℤ), M.IsGE m → IsIso ((derivedPushHom α f).app M))
    (h : ∀ M : ProEtale.BoundedConstructible (ProEtale.condensedRingObj Λ Y), M.obj.IsLE b →
      ((L((s)^*⟦Λ⟧)).obj ((R((f)_*⟦Λ⟧)).obj M.obj)).IsLE c)
    (K : ProEtale.BoundedConstructible (ProEtale.condensedRingObj Λ Y))
    (N : ProEtale.BoundedConstructible (ProEtale.condensedRingObj Λ' Y))
    (e : (Mod.extendScalars (ProEtale.coefficientMap α Y)).leftDerivedFunctor.obj K.obj ≅ N.obj)
    (hb : N.obj.IsLE b) :
    ((L((s)^*⟦Λ'⟧)).obj ((R((f)_*⟦Λ'⟧)).obj N.obj)).IsLE c := by
  obtain ⟨M, hM, ⟨e'⟩⟩ := truncateModel α K N e b hb
  let V := (R((f)_*⟦Λ⟧)).obj M.obj
  let F := Mod.extendScalars (ProEtale.coefficientMap α T)
  have := h M hM
  have hc := F.isLE_mapDerivedCategory_obj ((L((s)^*⟦Λ⟧)).obj V) c
  have := hpush M.obj _ M.property.1.1.choose_spec
  let i := (F.leftDerivedFunctorIsoMapDerivedCategory.app ((L((s)^*⟦Λ⟧)).obj V)).symm ≪≫
    (derivedPullIso α s).app V ≪≫ (L((s)^*⟦Λ'⟧)).mapIso
      (asIso ((derivedPushHom α f).app M.obj) ≪≫ (R((f)_*⟦Λ'⟧)).mapIso e')
  exact ⟨(t.le _).prop_of_iso i hc.le⟩

end Langlands.Geometry.Perverse
