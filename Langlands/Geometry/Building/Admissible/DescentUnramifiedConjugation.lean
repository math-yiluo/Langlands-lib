import Langlands.Geometry.Building.Admissible.DescentGaloisConjugate
import Langlands.Geometry.Building.CentralizerGaloisTransport
import Langlands.Geometry.Building.UnramifiedOmegaGaloisStable

/-!
# Coefficient conjugation on the unramified building data

Let `F` be a nonarchimedean local field, `K` its maximal unramified extension, `G` a group over
`F` and `T` an `F`-torus of `G` with `T_K` maximal `K`-split. For a Galois-stable apartment class
`D` of `T_K`, the building datum `UnramifiedBuildingDescent.buildingData` over `K` carries the
coefficient action of `Aut(K/F)` constructed in `UnramifiedBuildingDescentReduction`. This file
packages it as a `CoefficientConjugation` (`UnramifiedBuildingDescent.coefficientConjugation`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.UnramifiedBuildingDescent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private instance descentConjugationAffineHom {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (iT : T.toGrp ⟶ G)
  (hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G))
  (hiT : IsMaximalSplitTorus
    (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
  [Mono ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left]
  {D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)
    (IntegerValuation.order (MaximalUnramified.valuation F))}
  (C : CentralizerDatum
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
  (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
  (hD : KPApartmentData.GaloisStable F (inertiaFixedField F) iT D)

set_option maxHeartbeats 1600000 in
/-- The real cocharacter action of `Aut(K/F)` on `V(T_K)` is compatible, through restriction
of characters of `G_K` to `T_K`, with the dual action on `V(A_{G_K})`. -/
theorem restrictionEvaluation_galoisCocharacterAction
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (w : V ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)) :
    ((buildingData iT hGK hiT D C h6).enlargedTranslation
        (galoisCocharacterAction F (inertiaFixedField F) T σ w)).2 =
      centralGaloisMap F (inertiaFixedField F) G (MaximalUnramified.valuation F) σ
        ((buildingData iT hGK hiT D C h6).enlargedTranslation w).2 := by
  apply centralGaloisMap_ext
  intro χ
  rw [centralGaloisMap_apply]
  change eval _ (BruhatTits.Cartan.characterRestriction
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT) χ)
      (galoisCocharacterAction F (inertiaFixedField F) T σ w) =
    eval _ (BruhatTits.Cartan.characterRestriction
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)
      (rationalCharacters.galoisRepresentation F (inertiaFixedField F) G σ⁻¹ χ)) w
  rw [eval_galoisCocharacterAction_right,
    IntegerValuation.characterRestriction_galoisRepresentation]

set_option maxHeartbeats 1600000 in
/-- **Coefficient conjugation on the unramified building datum.** The semilinear action
`semilinearData` of `Aut(K/F)` on the reduced building, the coefficient action
`galoisAffineAction` on its apartment and the action `galoisCocharacterAction` on `V(T_K)`. -/
def coefficientConjugation :
    CoefficientConjugation (k := F) (K := inertiaFixedField F)
      (buildingData iT hGK hiT D C h6) where
  reduced := (semilinearData iT hGK hiT C h6 hD).action
  reduced_smul := (semilinearData iT hGK hiT C h6 hD).action_smul
  apartment := KPApartmentData.galoisAffineAction F (inertiaFixedField F) iT D hD
  reduced_apartmentMap σ x := (semilinearData iT hGK hiT C h6 hD).action_apartmentMap σ x
  cocharacter := galoisCocharacterAction F (inertiaFixedField F) T
  apartment_linear _ _ := rfl
  central_cocharacter σ w := restrictionEvaluation_galoisCocharacterAction iT hGK hiT C h6 σ w

@[simp] theorem coefficientConjugation_reduced
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) :
    (coefficientConjugation iT hGK hiT C h6 hD).reduced σ =
      (semilinearData iT hGK hiT C h6 hD).action σ :=
  rfl

end Langlands.Geometry.Building.UnramifiedBuildingDescent
