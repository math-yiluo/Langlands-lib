import Langlands.AbelianScheme.ComplexHomAlgebraicityProof
import Langlands.AbelianScheme.ComplexTorusUniformization
import Langlands.AbelianScheme.ComplexUniformizationComparison

/-! # Riemann's theorem for complex abelian schemes -/

namespace Langlands.AbelianScheme

/-- A polarized period lattice is the exponential kernel of an abelian scheme
over `ℂ`, and period-preserving linear maps lift uniquely to algebraic
homomorphisms. -/
theorem complexRiemann : ComplexRiemannStatement := by
  constructor
  · intro u d Λ _ _ R
    obtain ⟨A, ψ, hcont, hsurj, hker, hana⟩ := complexTorusUniformization d Λ R
    exact ⟨A, (u.obj A).uniformizationEquiv ψ hcont (hana 0) hker hsurj,
      (u.obj A).map_uniformizationEquiv ψ hcont (hana 0) hker hsurj⟩
  · intro u A B f hf
    obtain ⟨g, hg⟩ := complexHomAlgebraicity A B (u.obj A) (u.obj B) f hf
    have hdiff := u.coordinateDifferential_eq_of_exp g f hg
    exact ⟨g, hdiff, fun g' hg' => u.eq_of_coordinateDifferential_eq (hg'.trans hdiff.symm)⟩

end Langlands.AbelianScheme
