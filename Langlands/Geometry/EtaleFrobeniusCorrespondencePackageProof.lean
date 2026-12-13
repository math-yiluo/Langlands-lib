import Langlands.Geometry.EtaleFrobeniusPackageGlobalTrace
import Langlands.Geometry.EtaleFrobeniusPackageLocalTrace

/-! # The global and local comparisons for the Frobenius twist -/

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory

set_option autoImplicit false

set_option maxHeartbeats 450000 in
/-- The two comparison theorems apply to the pulled-back system and its given maps. -/
theorem frobeniusCorrespondencePackage : FrobeniusCorrespondencePackageStatement.{u, wX, wC, wR} := by
  intro k _ _ Ω _ _ _ X₀ X C₀ f₀ _ _ pr s hX c₁ c₂ _ _ _ hlegs
    Γ _ _ P hP prC hC c₂' hc₂ hc₂' 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hres hℓ A B
    _ _ _ L v hL j hj Fj hFj hFjΩ XΩ S φ v' 𝒦 c points R
  have : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : IsFinite P.V.hom := hP.2.1
  have : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) hX inferInstance
  have hg := packageGlobalComparison s P hP B S hc₂' hFjΩ φ v'
  have hl := packageLocalComparison s P hP B S hc₂' hFjΩ φ v'
  exact ⟨hg.1, hg.2.1, hg.2.2, hl⟩

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
