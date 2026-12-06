import Langlands.Geometry.Building.QuasiSplitScalarExtensionIndependenceStatement
import Langlands.Geometry.Building.ScalarExtensionIndependence.PinningChange
import Langlands.FieldTheory.FiniteGaloisCompositeOverField
import Langlands.GroupScheme.Torus.SplittingDescentHelpers

/-! # Proof of the choice independence of the quasi-split scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

/-- **KP §7.9.2: the quasi-split scalar extension does not depend on the choices.** -/
theorem quasiSplitScalarExtensionIndependence :
    QuasiSplitScalarExtensionIndependenceStatement.{u} := by
  unfold QuasiSplitScalarExtensionIndependenceStatement
  intro k ℓ _ _ _ _ _ G _ _ _ v hv hH B K₁ _ _ _ _ _ _ _ _ P₁ hj₁ hjc₁ K₂ _ _ _ _ _ _ _ _ P₂ hj₂
    hjc₂ C₁ C₂ a₁ ha₁ hCa₁ a₂ ha₂ hCa₂ e h x
  obtain ⟨K₃, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    Langlands.FieldTheory.exists_finiteGalois_containing_over k ℓ K₁ K₂
  have : FiniteDimensional ℓ K₃ := Module.Finite.of_restrictScalars_finite k ℓ K₃
  have : IsGalois ℓ K₃ := IsGalois.tower_top_of_isGalois k ℓ K₃
  have : FiniteDimensional K₁ K₃ := Module.Finite.of_restrictScalars_finite k K₁ K₃
  have : IsGalois K₁ K₃ := IsGalois.tower_top_of_isGalois k K₁ K₃
  have : FiniteDimensional K₂ K₃ := Module.Finite.of_restrictScalars_finite k K₂ K₃
  have : IsGalois K₂ K₃ := IsGalois.tower_top_of_isGalois k K₂ K₃
  have hT₁ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K₃)).obj P₁.torus).toGrp :=
    IsSplitTorus.baseChange_fieldTower k K₁ K₃ P₁.torus.toGrp P₁.isSplitTorus_baseChange
  have hT₂ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K₃)).obj P₂.torus).toGrp :=
    IsSplitTorus.baseChange_fieldTower k K₂ K₃ P₂.torus.toGrp P₂.isSplitTorus_baseChange
  have hA₁ := quasiSplitFiniteSeparableExtension_embedding_eq_freshPinning hv hH P₁ B hj₁ hjc₁ hT₁
    C₁ a₁ ha₁ hCa₁ x
  have hA₂ := quasiSplitFiniteSeparableExtension_embedding_eq_freshPinning hv hH P₂ B hj₂ hjc₂ hT₂
    C₂ a₂ ha₂ hCa₂ x
  have hB := quasiSplitFiniteSeparableExtension_torusChange hv hH B
    (freshPinning P₁ B hj₁ K₃ hjc₁ hT₁) hj₁ hjc₁ (freshPinning P₂ B hj₂ K₃ hjc₂ hT₂) hj₂ hjc₂
    C₁ C₂ a₁ ha₁ hCa₁ a₂ ha₂ hCa₂ e h x
  rw [hA₁, hA₂]
  exact hB

end Langlands.Geometry.Building
