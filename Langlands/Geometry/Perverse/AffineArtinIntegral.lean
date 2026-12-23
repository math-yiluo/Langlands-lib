import Langlands.Geometry.Perverse.AffineArtinFinite
import Langlands.Geometry.Perverse.Basic
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStarDeligne
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UniformExtBoundIntegers

/-! # Integral affine vanishing by reduction at the geometric point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PadicAlgCl
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived proEtaleDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ) {X Y T : Scheme.{u}}

set_option maxHeartbeats 1000000 in
/-- First reduction of the inverse image identifies with inverse image of
first reduction, using the residue-field module comparison. -/
def reductionPullIso (s : T ⟶ X)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (ProEtale.condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X))) :
    (ProEtale.derivedReduction T ℓ E).obj ((L((s)^*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj K) ≅
      (ProEtale.upperStar (ModuleCat.{u + 1} (ProEtale.ResidueFieldCoeff.{u} ℓ E)) s).mapDerivedCategory.obj
        ((ProEtale.derivedReduction X ℓ E).obj K) :=
  (ProEtale.residueFieldModuleSheaf T ℓ E).mapDerivedCategory.mapIso
      ((derivedUpperStarExtendScalarsIso (Profinite.padicIntegersRingObjToResidueField ℓ E.1) s).app K) ≪≫
    (ProEtale.residueFieldDerivedUpperStarIso ℓ E.1 s).app
      ((Mod.extendScalars (ProEtale.padicIntegersToResidueField X ℓ E)).leftDerivedFunctor.obj K) ≪≫
    (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory _ s).app _

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
  (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f]

include a in
private theorem integralConstructible
    (K : ProEtale.BoundedConstructible (ProEtale.condensedRingObj
      (Profinite.padicIntegersRingObj ℓ E.1) Y)) :
    ProEtale.boundedConstructible (ProEtale.condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)
      ((R((f)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj K.obj) := by
  have : LocallyOfFiniteType (Over.mk a).hom := ‹LocallyOfFiniteType a›
  have : QuasiCompact (Over.mk a).hom := ‹QuasiCompact a›
  have : IsSeparated (Over.mk a).hom := ‹IsSeparated a›
  have : LocallyOfFiniteType (Over.mk (f ≫ a)).hom := inferInstanceAs (LocallyOfFiniteType (f ≫ a))
  have : QuasiCompact (Over.mk (f ≫ a)).hom := inferInstanceAs (QuasiCompact (f ≫ a))
  have : IsSeparated (Over.mk (f ≫ a)).hom := inferInstanceAs (IsSeparated (f ≫ a))
  let p : Over.mk (f ≫ a) ⟶ Over.mk a := Over.homMk f rfl
  exact PadicIntegersRingObj.boundedConstructible_rightDerivedLowerStar_obj ℓ E.1 p K

set_option maxHeartbeats 1500000 in
include a in
/-- The integral pointwise bound follows by Nakayama after pulling back the
direct image, so no base change for `f` at the point is needed. -/
theorem affineArtinIntegral {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (d r : ℕ) (hd : topologicalKrullDim Y ≤ (d : ℕ∞))
    (hr : topologicalKrullDim (closure {s.base (IsLocalRing.closedPoint Ω)} : Set X) = r)
    (K : ProEtale.BoundedConstructible (ProEtale.condensedRingObj
      (Profinite.padicIntegersRingObj ℓ E.1) Y)) (b : ℤ) (hb : K.obj.IsLE b) :
    ((L((s)^*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj
      ((R((f)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj K.obj)).IsLE (b + (↑d - ↑r)) := by
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (f ≫ a)
  have : Finite (ProEtale.ResidueFieldCoeff.{u} ℓ E) :=
    inferInstanceAs (Finite (ULift.{u + 1} (integersResidueField ℓ E.1)))
  have := ProEtale.hasInvertibleExponent_residueFieldCoeff ℓ E (𝟙 (Spec (.of k)))
  have hK := integralConstructible ℓ E a f K
  refine isLE_of_isLE_derivedReduction
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ s _ hK) _ ?_
  obtain ⟨m, hm⟩ := K.property.1.1
  have e := (nonempty_derivedReduction_rightDerivedLowerStar_iso ℓ E f K.obj m).some
  have := ProEtale.isLE_derivedReduction_obj K.obj b
  have h := affineArtinProEtale a f s d r hd hr _
    (ProEtale.boundedConstructible_derivedReduction_obj Y ℓ E K.obj K.property) b
  let e' := reductionPullIso ℓ E s ((R((f)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj K.obj) ≪≫
    (ProEtale.upperStar (ModuleCat.{u + 1} (ProEtale.ResidueFieldCoeff.{u} ℓ E)) s).mapDerivedCategory.mapIso e
  exact ⟨(DerivedCategory.TStructure.t.le _).prop_of_iso e'.symm h.le⟩

end Langlands.Geometry.Perverse
