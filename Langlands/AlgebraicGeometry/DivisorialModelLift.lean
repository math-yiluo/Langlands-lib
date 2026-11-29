import Langlands.AlgebraicGeometry.ProperDivisorialModel

/-! # Lifting a dominant morphism at a divisorial centre -/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

noncomputable section

namespace Langlands.AlgebraicGeometry

open Langlands.CommutativeAlgebra

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f] (x : X) [ValuationRing (X.presheaf.stalk x)]
  (m : ProperDivisorialModel (restrictedStalkValuation f x) (restrictedValuationCenter f x))

private def restrictedValuationToStalk : restrictedStalkValuation f x →+* X.presheaf.stalk x :=
  (stalkEquivImage X x).symm.toRingHom.comp
    (valuationComapHom (sourceStalkValuation x) (dominantFunctionFieldMap f).hom)

private instance : IsLocalHom (restrictedValuationToStalk f x) := by
  dsimp only [restrictedValuationToStalk]
  have : IsLocalHom (stalkEquivImage X x).symm.toRingHom := ⟨fun a ha ↦ by simpa using ha⟩
  let j : restrictedStalkValuation f x →+* sourceStalkValuation x :=
    valuationComapHom (sourceStalkValuation x) (dominantFunctionFieldMap f).hom
  have : IsLocalHom j := inferInstanceAs (IsLocalHom
    (valuationComapHom (sourceStalkValuation x) (dominantFunctionFieldMap f).hom))
  exact RingHom.isLocalHom_comp _ j

private theorem restrictedValuationToStalk_comp :
    (restrictedValuationToStalk f x).comp (stalkToRestrictedValuation f x) = (f.stalkMap x).hom := by
  rw [restrictedValuationToStalk, RingHom.comp_assoc, valuationComapHom_stalkToRestrictedValuation]
  ext a
  exact (stalkEquivImage X x).symm_apply_apply (f.stalkMap x a)

/-- The map from the source local scheme to the modified target obtained by
pulling the restricted valuation's centre back to the source stalk. -/
def divisorialModelStalkLift : Spec (X.presheaf.stalk x) ⟶ m.Z :=
  Spec.map (CommRingCat.ofHom (restrictedValuationToStalk f x)) ≫ m.center

theorem divisorialModelStalkLift_comp :
    divisorialModelStalkLift f x m ≫ m.modification = X.fromSpecStalk x ≫ f := by
  rw [divisorialModelStalkLift, Category.assoc, m.center_comp, restrictedValuationCenter,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    restrictedValuationToStalk_comp, CommRingCat.ofHom_hom,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem divisorialModelStalkLift_closedPoint :
    divisorialModelStalkLift f x m (IsLocalRing.closedPoint (X.presheaf.stalk x)) =
      m.center (IsLocalRing.closedPoint (restrictedStalkValuation f x)) := by
  rw [divisorialModelStalkLift, Scheme.Hom.comp_apply]
  change m.center (PrimeSpectrum.comap (restrictedValuationToStalk f x)
    (IsLocalRing.closedPoint (X.presheaf.stalk x))) = _
  rw [IsLocalRing.comap_closedPoint]

/-- The lift spreads out on an open neighbourhood of the valuation point,
and takes that point to the height-one centre on the new model. -/
theorem exists_partialMap_to_divisorialModel :
    ∃ (r : X.PartialMap m.Z) (hx : x ∈ r.domain),
      r.hom ≫ m.modification = r.domain.ι ≫ f ∧
        ringKrullDim (m.Z.presheaf.stalk (r.hom ⟨x, hx⟩)) = 1 := by
  have : IsProper m.modification := m.isProper_modification
  let a := divisorialModelStalkLift f x m
  have ha := divisorialModelStalkLift_comp f x m
  let r := Scheme.PartialMap.ofFromSpecStalk f m.modification a ha
  have hx := Scheme.PartialMap.mem_domain_ofFromSpecStalk f m.modification a ha
  have hcomp := Scheme.PartialMap.ofFromSpecStalk_comp f m.modification a ha
  have hstalk := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk f m.modification a ha
  have hpt : r.hom ⟨x, hx⟩ = m.center (IsLocalRing.closedPoint (restrictedStalkValuation f x)) := by
    have h := congrArg (fun g : Spec (X.presheaf.stalk x) ⟶ m.Z ↦
      g (IsLocalRing.closedPoint (X.presheaf.stalk x))) hstalk
    change (r.domain.fromSpecStalkOfMem x hx ≫ r.hom)
      (IsLocalRing.closedPoint (X.presheaf.stalk x)) =
      divisorialModelStalkLift f x m (IsLocalRing.closedPoint (X.presheaf.stalk x)) at h
    rw [Scheme.Hom.comp_apply, divisorialModelStalkLift_closedPoint] at h
    have hclose : r.domain.fromSpecStalkOfMem x hx (IsLocalRing.closedPoint (X.presheaf.stalk x)) =
        (⟨x, hx⟩ : r.domain) := by
      apply Subtype.ext
      exact (congrArg (fun g : Spec (X.presheaf.stalk x) ⟶ X ↦
        g (IsLocalRing.closedPoint (X.presheaf.stalk x)))
        (Scheme.Opens.fromSpecStalkOfMem_ι r.domain x hx)).trans
          (Scheme.fromSpecStalk_closedPoint (x := x))
    rwa [hclose] at h
  exact ⟨r, hx, hcomp, by rw [hpt]; exact m.center_height_one⟩

end Langlands.AlgebraicGeometry
