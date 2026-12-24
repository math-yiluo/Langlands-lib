import Langlands.Geometry.Building.UnramifiedBuildingDescentReduction
import Langlands.Geometry.Building.UnramifiedSpecialApartmentChamberStatement
import Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement

/-! # Stable chambers of two special tori in one apartment chart -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open AffineRootSystem AffineRootSystem.GalleryGeometry UnramifiedBuildingDescent

open private extendedAffineHom from Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
attribute [local instance] extendedAffineHom

set_option maxHeartbeats 800000 in
/-- A conjugating point between special tori gives stable ordinary chambers for
both the original and twisted coefficient actions on the first apartment. -/
def PrasadUnramifiedStableChambersStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (iS : S.toGrp ⟶ G),
    IsMaximalSplitTorus iS →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ G)
      (f : S ⟶ T),
      CommGroupScheme.groupHom f ≫ iT = iS →
      IsClosedSubgroup iT →
      letI : IsAffineHom G.X.hom := hG.isAffineHom
      ∀ (hiT : IsMaximalSplitTorus
          (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
          ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)),
        haveI : Mono ((GroupScheme.baseChange
            (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left :=
          mono_of_isMaximalSplitTorus hiT
        ∀ (D : KPApartmentData
            (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
            ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)
            (IntegerValuation.order (MaximalUnramified.valuation F)))
          (C : CentralizerDatum
            (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
            ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
          (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
          (hD : KPApartmentData.GaloisStable F (inertiaFixedField F) iT D)
          (hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G))
          (S' : CommGroupScheme (Spec (CommRingCat.of F))) (iS' : S'.toGrp ⟶ G),
          IsMaximalSplitTorus iS' →
          ∀ (T' : CommGroupScheme (Spec (CommRingCat.of F))) (iT' : T'.toGrp ⟶ G)
            (f' : S' ⟶ T'),
            CommGroupScheme.groupHom f' ≫ iT' = iS' →
            IsClosedSubgroup iT' →
            IsMaximalSplitTorus
              (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T')
              ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT') →
            ∀ (e : (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T ≅
                (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T')
              (t : rationalPoints (baseChanged F (inertiaFixedField F) G)),
              (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT ≫
                (GroupScheme.innerIso (baseChanged F (inertiaFixedField F) G) t).hom =
                CommGroupScheme.groupHom e.hom ≫
                  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT' →
              let A := semilinearData iT hGK hiT C h6 hD
              ∃ x y : D.Apartment, IsRegular D.affineRoots x ∧ IsRegular D.affineRoots y ∧
                ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
                  ∃ (d : normalizerPoints
                      (T := (CommGroupScheme.baseChange (algebraBaseMap F
                        (inertiaFixedField F))).obj T)
                      ((GroupScheme.baseChange
                        (algebraBaseMap F (inertiaFixedField F))).map iT))
                    (a : D.Apartment ≃ᵃ[ℝ] D.Apartment),
                    d.val = t⁻¹ * rationalConjugate F (inertiaFixedField F) G σ t ∧
                    a ∈ rootStabilizer D.affineRoots ∧ (∀ z, a z = A.apartment σ z) ∧
                    facetRel D.affineRoots x (a x) ∧ facetRel D.affineRoots y (d • a y)

end Langlands.Geometry.Building
