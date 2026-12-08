import Langlands.Correspondence.Laumon.LocalFourierStalkConstantExtension
import Langlands.Correspondence.Laumon.EndWildInertiaBaseChange

/-!
# Local Fourier stalks under a finite extension of the constants

Proof of `TameLocalFourierConstantExtensionStatement` (Laumon 1987, (2.5.2)): restriction along
the fixed embedding of separable generic closures maps the wild inertia over `k₁` onto the wild
inertia over `k`, and the degree-one local Fourier stalk is preserved by the extension of the
constants, with the character pulled back by the trace and the action restricted.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- Restriction along the fixed embedding of separable generic closures maps the wild inertia
over `k₁` onto the wild inertia over `k`. -/
theorem surjOn_endConstantExtensionRes_endWildInertia (k k₁ : Type u) [Field k] [Fintype k]
    [Field k₁] [Fintype k₁] [Algebra k k₁] :
    Set.SurjOn (endConstantExtensionRes k k₁) (endWildInertia k₁) (endWildInertia k) := by
  intro w hw
  rw [← endWildInertiaBaseChange k k₁ (endClosureMap k k₁) (sepClosureMap_algebraMap _)] at hw
  obtain ⟨v, hv, hvw⟩ := Subgroup.mem_map.mp hw
  exact ⟨v, hv, hvw⟩

/-- **Laumon (1987), (2.5.2).** Local Fourier stalks are preserved by a finite extension of the
constants. -/
theorem tameLocalFourierConstantExtension : TameLocalFourierConstantExtensionStatement.{u} := by
  intro k k₁ _ _ _ _ _ ℓ _ _ _ ψ _ φ S V _
  exact ⟨surjOn_endConstantExtensionRes_endWildInertia k k₁,
    exists_localFourierStalk_constantExtension ℓ ψ φ S V⟩

end Langlands.Henniart.Laumon
