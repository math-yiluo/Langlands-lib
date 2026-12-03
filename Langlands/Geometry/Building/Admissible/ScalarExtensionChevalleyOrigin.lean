import Langlands.Geometry.Building.PinnedChevalleyApartment
import Langlands.Geometry.Building.SplitApartmentGaloisFixedPoint
import Langlands.Geometry.Building.CrossTorusApartment
import Langlands.Geometry.Building.Admissible.SplitAdaptedFixedPoint
import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.Rational.RootMapGaloisRationalPoints

/-! # The Chevalley origin of a Galois-compatible pinning in a split apartment -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace ChevalleyOrigin

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k ℓ G)

local notation "b" => algebraBaseMap k ℓ
local notation "G_ℓ" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k ℓ)) G
local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange
  (algebraBaseMap k ℓ)) P.torus
local notation "t_ℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange
  (algebraBaseMap k ℓ)) P.inclusion

private instance originAffine : IsAffineHom (G_ℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

private instance pinningMono : Mono P.pinning.inclusion.hom.hom.left := by
  let : IsClosedImmersion P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1
  infer_instance

variable (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective vℓ)

/-- The square comparing the pinning torus with the base-changed descended torus. -/
theorem inclusion_square :
    P.pinning.inclusion ≫ (Iso.refl G_ℓ).hom =
      CommGroupScheme.groupHom P.torusIso.hom ≫ t_ℓ := by
  rw [Iso.refl_hom, Category.comp_id, P.inclusion_eq]

variable [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion).hom.hom.left]

/-- The pinned Chevalley apartment transported to the base-changed descended torus. -/
def transportedApartment : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ) :=
  (P.pinning.chevalleyApartment P.pinning.chevalleyGroup (IntegerValuation.additiveOrder vℓ)
      (IntegerValuation.order vℓ) (IntegerValuation.additiveOrder_unit vℓ)
      (IntegerValuation.additiveOrder_three_le_encard vℓ hv)).transport
    P.torusIso (Iso.refl G_ℓ) (inclusion_square P)

/-- The transported pinned Chevalley origin. -/
def transportedOrigin : (transportedApartment P vℓ hv).Apartment :=
  (P.pinning.chevalleyApartment P.pinning.chevalleyGroup (IntegerValuation.additiveOrder vℓ)
      (IntegerValuation.order vℓ) (IntegerValuation.additiveOrder_unit vℓ)
      (IntegerValuation.additiveOrder_three_le_encard vℓ hv)).apartmentTransportEquiv
    P.torusIso (Iso.refl G_ℓ) (inclusion_square P)
    (P.pinning.chevalleyApartmentOrigin P.pinning.chevalleyGroup
      (IntegerValuation.additiveOrder vℓ) (IntegerValuation.order vℓ)
      (IntegerValuation.additiveOrder_unit vℓ)
      (IntegerValuation.additiveOrder_three_le_encard vℓ hv))

theorem transportedOrigin_value (a : characterLattice P.pinning.torus) (g : rationalPoints G_ℓ) :
    (transportedOrigin P vℓ hv).val (characterLattice.congr P.torusIso a) g =
      (P.pinning.chevalleyApartmentOrigin P.pinning.chevalleyGroup
        (IntegerValuation.additiveOrder vℓ) (IntegerValuation.order vℓ)
        (IntegerValuation.additiveOrder_unit vℓ)
        (IntegerValuation.additiveOrder_three_le_encard vℓ hv)).val a g := by
  have h := KPApartmentData.apartmentTransportEquiv_value P.torusIso (Iso.refl G_ℓ)
    (inclusion_square P)
    (P.pinning.chevalleyApartment P.pinning.chevalleyGroup (IntegerValuation.additiveOrder vℓ)
      (IntegerValuation.order vℓ) (IntegerValuation.additiveOrder_unit vℓ)
      (IntegerValuation.additiveOrder_three_le_encard vℓ hv))
    (P.pinning.chevalleyApartmentOrigin P.pinning.chevalleyGroup
      (IntegerValuation.additiveOrder vℓ) (IntegerValuation.order vℓ)
      (IntegerValuation.additiveOrder_unit vℓ)
      (IntegerValuation.additiveOrder_three_le_encard vℓ hv)) a g
  have hid : ∀ y : rationalPoints G_ℓ, rationalPoints.map (𝟙 G_ℓ) y = y := fun y => by
    simp [rationalPoints.map_apply]
  rw [Iso.refl_hom, hid] at h
  exact h

/-- The supplied apartment class is the transported pinned Chevalley class. -/
theorem eq_transportedApartment (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ)) :
    D = transportedApartment P vℓ hv := by
  refine KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus hG hT ht ?_ D _
  intro x y
  unfold IntegerValuation.order
  rw [map_mul, toAdd_mul, Int.cast_add]

/-- The Chevalley origin of the pinning, as a point of the supplied apartment class. -/
def origin (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ)) : D.Apartment :=
  ⟨(transportedOrigin P vℓ hv).val, by
    rw [eq_transportedApartment P vℓ hv hG hT ht D]
    exact (transportedOrigin P vℓ hv).mem⟩

theorem origin_value (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (a : characterLattice P.pinning.torus) (g : rationalPoints G_ℓ) :
    (origin P vℓ hv hG hT ht D).val (characterLattice.congr P.torusIso a) g =
      (P.pinning.chevalleyApartmentOrigin P.pinning.chevalleyGroup
        (IntegerValuation.additiveOrder vℓ) (IntegerValuation.order vℓ)
        (IntegerValuation.additiveOrder_unit vℓ)
        (IntegerValuation.additiveOrder_three_le_encard vℓ hv)).val a g :=
  transportedOrigin_value P vℓ hv a g

/-- On every Chevalley root coordinate the origin takes the order of the parameter. -/
theorem origin_rootCoord (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (a : P.pinning.rootIndex) (c : ℓ) :
    (origin P vℓ hv hG hT ht D).val
        (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a))
        (P.pinning.chevalleyRootCoordEquiv P.pinning.chevalleyGroup a
          (Multiplicative.ofAdd c) : rationalPoints G_ℓ) =
      IntegerValuation.additiveOrder vℓ c := by
  rw [origin_value]
  exact P.pinning.chevalleyApartmentOrigin_value _ _ _ _ _ a c

/-- On the supplied normalized simple-root maps the origin takes the order of the parameter. -/
theorem origin_simpleRoot (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (a : P.pinning.base.support) (c : ℓ) :
    (origin P vℓ hv hG hT ht D).val
        (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a.val))
        ((P.rootMaps a).toRootParametrization.rationalPoint c) =
      IntegerValuation.additiveOrder vℓ c := by
  rw [origin_value]
  exact P.pinning.chevalleyApartmentOrigin_normalizedRootValue _ _ _ _ _ a (P.rootMaps a) c

end ChevalleyOrigin

end Langlands.Geometry.Building
