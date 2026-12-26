import Langlands.Geometry.Building.PrasadUnramifiedStableChambersStatement
import Langlands.Geometry.Building.PrasadStableSubsetStatement

/-! # Rational transport of special apartments over a maximal unramified extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open UnramifiedBuildingDescent Langlands.BruhatTits.IntegralModels

open private extendedAffineHom from Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
attribute [local instance] extendedAffineHom

set_option maxHeartbeats 2000000 in
/-- Rational transport of special apartments by the neutral model of a
bounded, setwise stable subset. The same rational element centralizes every
common split torus and transports the fixed loci. -/
def PrasadSpecialApartmentStatement : Prop :=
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
              let B := buildingData iT hGK hiT D C h6
              let A := semilinearData iT hGK hiT C h6 hD
              let U := B.apartmentMap '' Set.univ
              let Y := {z : B.ReducedBuilding | ∀ σ, A.action σ z = z}
              ∀ (E : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))
                (Ω : Set B.Apartment), Ω.Nonempty →
                (∀ a : B.Apartment →ᵃ[ℝ] ℝ, BddAbove (a '' Ω)) →
                (∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F, A.apartment σ '' Ω = Ω) →
                B.apartmentMap '' Ω ⊆ t • U →
                ∃ (M : RelativeComponentModelData ↥𝒪[F] F G) (hZ : IsTorus B.centralizer.Z),
                  M.neutral.integralPoints = (⨅ x ∈ Ω, B.moyPrasad hZ x 0).comap
                    (rationalExtend F (inertiaFixedField F) G) ∧
                  ∃ g ∈ M.neutral.integralPoints,
                    let r := rationalExtend F (inertiaFixedField F) G g
                    r ∈ E.zeroPoints ⊓ B.pointwiseFixer (U ∩ t • U) ∧
                    r • U = t • U ∧ r • (U ∩ Y) = (t • U) ∩ Y ∧
                    (∃ e' : (CommGroupScheme.baseChange (algebraBaseMap F
                        (inertiaFixedField F))).obj T ≅
                        (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T',
                      B.i ≫ (GroupScheme.innerIso (baseChanged F (inertiaFixedField F) G) r).hom =
                        CommGroupScheme.groupHom e'.hom ≫
                          (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT') ∧
                    ∀ (R : CommGroupScheme (Spec (CommRingCat.of F))) (j : R.toGrp ⟶ G),
                      IsSplitTorus R.toGrp → ∀ (p : R ⟶ T) (p' : R ⟶ T'),
                        CommGroupScheme.groupHom p ≫ iT = j →
                        CommGroupScheme.groupHom p' ≫ iT' = j → g ∈ centralizerPoints j

end Langlands.Geometry.Building
