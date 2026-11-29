import Langlands.Correspondence.Laumon.CondensedCharacterComparison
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

private theorem condensedEvaluation_id_over {X : Scheme.{u}} (Y : Over X)
    {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (i : M ⟶ (CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left)) :
    condensedEvaluation Λ Y.hom (𝟙 Y) i =
      (CondensedRing.upperStar Λ Y.hom).map i ≫
        (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app
          (condensedUnit Λ Y.left) := by
  let P := (CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left)
  have hi : i ≫ condensedPull Λ (𝟙 Y) = i :=
    (congrArg (fun t : P ⟶ P ↦ i ≫ t) (condensedPull_id Λ Y)).trans (Category.comp_id i)
  unfold condensedEvaluation
  exact congrArg (fun t : M ⟶ P ↦ (CondensedRing.upperStar Λ Y.hom).map t ≫
    (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (condensedUnit Λ Y.left)) hi

/-- On a split self-pullback, evaluation at the identity sheet is the invertible
adjoint of the character image inclusion. -/
theorem isIso_character_coverAdjoint_over {X : Scheme.{u}} (Y : Over X)
    [WeaklyEtale Y.hom] (G : Type*) [AddCommGroup G] [Fintype G]
    (σ : Multiplicative G →* Aut Y) (χ : AddChar G (MonObj.Γ Λ))
    (hq : IsUnit (Fintype.card G : MonObj.Γ Λ))
    (hc : Nonempty (IsColimit (Cofan.mk (pullback Y.hom Y.hom)
      (fun a : G ↦ pullback.lift (σ (Multiplicative.ofAdd a)).asIso.hom.left (𝟙 Y.left)
        ((Over.w (σ (Multiplicative.ofAdd a)).asIso.hom).trans (Category.id_comp Y.hom).symm))))) :
    IsIso ((CondensedRing.upperStar Λ Y.hom).map
      (image.ι (condensedProjector Λ G Y
        (fun a ↦ (σ (Multiplicative.ofAdd a)).asIso.hom) χ).asHom) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app
        (condensedUnit Λ Y.left)) := by
  have h := condensedCharacterImage_rootEvaluation_isIso Λ Y G σ χ hq Y.hom (𝟙 Y) hc
  rwa [condensedEvaluation_id_over Λ Y] at h

/-- Evaluation transports invertibility of the cover adjoint along a map in the over category. -/
theorem coverMap_adjoint_isIso_over {X : Scheme.{u}} {P Q : Over X}
    (f : P ⟶ Q)
    {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (i : M ⟶ (CondensedRing.lowerStar Λ Q.hom).obj (condensedUnit Λ Q.left))
    (h : IsIso ((CondensedRing.upperStar Λ Q.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left))) :
    IsIso ((CondensedRing.upperStar Λ P.hom).map (i ≫ condensedPull Λ f) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ P.hom).counit.app (condensedUnit Λ P.left)) :=
  coverMap_adjoint_isIso Λ P.hom f i h

/-- A map to a split character cover trivializes the character image on its domain. -/
theorem isIso_character_coverMapAdjoint {X : Scheme.{u}} {P Q : Over X}
    (f : P ⟶ Q) [WeaklyEtale Q.hom] (G : Type*) [AddCommGroup G] [Fintype G]
    (σ : Multiplicative G →* Aut Q) (χ : AddChar G (MonObj.Γ Λ))
    (hq : IsUnit (Fintype.card G : MonObj.Γ Λ))
    (hc : Nonempty (IsColimit (Cofan.mk (pullback Q.hom Q.hom)
      (fun a : G ↦ pullback.lift (σ (Multiplicative.ofAdd a)).asIso.hom.left (𝟙 Q.left)
        ((Over.w (σ (Multiplicative.ofAdd a)).asIso.hom).trans (Category.id_comp Q.hom).symm))))) :
    IsIso ((CondensedRing.upperStar Λ P.hom).map
      (image.ι (condensedProjector Λ G Q
        (fun a ↦ (σ (Multiplicative.ofAdd a)).asIso.hom) χ).asHom ≫ condensedPull Λ f) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ P.hom).counit.app (condensedUnit Λ P.left)) :=
  coverMap_adjoint_isIso_over Λ f _ (isIso_character_coverAdjoint_over Λ Q G σ χ hq hc)

/-- Two invertibly evaluated eigenmaps with the same character identify their domains
with the same projector image. -/
theorem nonempty_iso_of_condensedEigenmaps {X : Scheme.{u}} (P : Over X)
    [IsFinite P.hom] [Etale P.hom] (hsurj : Function.Surjective P.hom.base)
    (G : Type u) [AddCommGroup G] [Fintype G] (σ : Multiplicative G →* Aut P)
    (χ : AddChar G (MonObj.Γ Λ)) (hq : IsUnit (Fintype.card G : MonObj.Γ Λ))
    (htrans : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a b : Spec (.of Ω) ⟶ P.left), a ≫ P.hom = b ≫ P.hom →
        ∃ g : G, a = b ≫ (σ (Multiplicative.ofAdd g)).asIso.hom.left)
    {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (i : M ⟶ (CondensedRing.lowerStar Λ P.hom).obj (condensedUnit Λ P.left))
    (j : N ⟶ (CondensedRing.lowerStar Λ P.hom).obj (condensedUnit Λ P.left))
    (hi : CondensedEigenmap Λ P G σ χ i) (hj : CondensedEigenmap Λ P G σ χ j) :
    Nonempty (M ≅ N) := by
  have hi' := isIso_condensedEigenmap_factor Λ P hsurj G σ χ hq htrans i hi
  have hj' := isIso_condensedEigenmap_factor Λ P hsurj G σ χ hq htrans j hj
  exact ⟨(@asIso _ _ _ _ _ hi') ≪≫ (@asIso _ _ _ _ _ hj').symm⟩

/-- A character eigenmap for the product character identifies its domain with the tensor
of the two character domains. -/
theorem nonempty_iso_tensor_of_condensedEigenmaps {X : Scheme.{u}} (P : Over X)
    [IsFinite P.hom] [Etale P.hom] (hsurj : Function.Surjective P.hom.base)
    (G : Type u) [AddCommGroup G] [Fintype G] (σ : Multiplicative G →* Aut P)
    (χ₁ χ₂ χ : AddChar G (MonObj.Γ Λ)) (w : χ = χ₁ * χ₂)
    (hq : IsUnit (Fintype.card G : MonObj.Γ Λ))
    (htrans : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a b : Spec (.of Ω) ⟶ P.left), a ≫ P.hom = b ≫ P.hom →
        ∃ g : G, a = b ≫ (σ (Multiplicative.ofAdd g)).asIso.hom.left)
    {M₁ M₂ N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (i₁ : M₁ ⟶ (CondensedRing.lowerStar Λ P.hom).obj (condensedUnit Λ P.left))
    (i₂ : M₂ ⟶ (CondensedRing.lowerStar Λ P.hom).obj (condensedUnit Λ P.left))
    (j : N ⟶ (CondensedRing.lowerStar Λ P.hom).obj (condensedUnit Λ P.left))
    (h₁ : CondensedEigenmap Λ P G σ χ₁ i₁) (h₂ : CondensedEigenmap Λ P G σ χ₂ i₂)
    (hj : CondensedEigenmap Λ P G σ χ j) :
    Nonempty (M₁ ⊗ M₂ ≅ N) := by
  subst χ
  exact nonempty_iso_of_condensedEigenmaps Λ P hsurj G σ (χ₁ * χ₂) hq htrans _ j
    (condensedEigenmap_tensor Λ P G σ χ₁ χ₂ i₁ i₂ h₁ h₂) hj

end AlgebraicGeometry.ArtinSchreierTrace
