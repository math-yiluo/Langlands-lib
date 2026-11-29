import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.ArtinSchreierCoefficientPull
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.CondensedCharacterRootEvaluation

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ArtinSchreierTrace

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ]

attribute [local irreducible] CondensedRing.upperStar CondensedRing.lowerStar
  CondensedRing.upperStarLowerStarAdjunction

private theorem condensedEvaluation_id {X T : Scheme.{u}} (x : T ⟶ X)
    {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (i : M ⟶ (CondensedRing.lowerStar Λ x).obj (condensedUnit Λ T)) :
    condensedEvaluation Λ x (𝟙 (Over.mk x)) i =
      (CondensedRing.upperStar Λ x).map i ≫
        (CondensedRing.upperStarLowerStarAdjunction Λ x).counit.app (condensedUnit Λ T) := by
  rw [condensedEvaluation, condensedPull_id, Category.comp_id]

/-- Evaluation at the diagonal of a split cover makes the image adjoint invertible. -/
theorem isIso_character_coverAdjoint {X T : Scheme.{u}} (π : T ⟶ X)
    [WeaklyEtale π] (G : Type*) [AddCommGroup G] [Fintype G]
    (σ : Multiplicative G →* Aut (Over.mk π)) (χ : AddChar G (MonObj.Γ Λ))
    (hq : IsUnit (Fintype.card G : MonObj.Γ Λ))
    (hc : Nonempty (IsColimit (Cofan.mk (pullback π π)
      (fun a : G ↦ pullback.lift (σ (Multiplicative.ofAdd a)).asIso.hom.left (𝟙 T)
        ((Over.w (σ (Multiplicative.ofAdd a)).asIso.hom).trans (Category.id_comp π).symm))))) :
    IsIso ((CondensedRing.upperStar Λ π).map
      (image.ι (condensedProjector Λ G (Over.mk π)
        (fun a ↦ (σ (Multiplicative.ofAdd a)).asIso.hom) χ).asHom) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (condensedUnit Λ T)) := by
  have h := condensedCharacterImage_rootEvaluation_isIso Λ (Over.mk π) G σ χ hq π (𝟙 _) hc
  rwa [condensedEvaluation_id Λ π] at h

end AlgebraicGeometry.ArtinSchreierTrace
