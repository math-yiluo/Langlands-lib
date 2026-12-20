import Langlands.Endoscopy.Weighted.DiagramDescentTransport
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.Endoscopy.Weighted.DescentLeviTransportProof

/-! # Proof of `DiagramDescentTransportStatement` from its two inputs -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

/-- The composite follows from the two statements it combines. -/
theorem diagramDescentTransport_of (h₁ : DiagramToralTransportStatement)
    (h₂ : DescentLeviTransportStatement) : DiagramDescentTransportStatement := by
  intro F K _ _ _ _ _ M _ _ g i x Z₀ n f e N y S hZ htr hf himg V hSV hcov huniq
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have : IsAffine n.group.X.left := isAffine_of_isAffineHom n.group.X.hom
  obtain ⟨Z₁, hZ₁, hall⟩ := h₁ g i x
  rw [hZ₁] at hZ
  subst hZ
  obtain ⟨hWne, hV, hW⟩ := hall n f e N y htr
  exact h₂ f N y Z₀ _ V S hf himg hV hWne hW hSV hcov huniq

/-- The transport of a diagram's toral class into the Levi
(`DiagramDescentTransportStatement`). -/
theorem diagramDescentTransport : DiagramDescentTransportStatement :=
  diagramDescentTransport_of diagramToralTransport descentLeviTransport

end Langlands.Endoscopy.Weighted
