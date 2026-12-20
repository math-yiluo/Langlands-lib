import Langlands.Endoscopy.Parameter.WeilArthurBlock

/-! # Weil labels and the matrix test in the initial case -/

namespace Langlands.Endoscopy.CoTempered
open Parameter Langlands.VirtualRepresentation.Weil ExactCoefficients

universe u w

/-- Two irreducible matrix representations with singleton constituent
multisets in an injectively labelled family have the same label precisely
when they admit an invertible intertwiner. -/
def InitialWeilMatchStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {m n : ℕ}
    {ρ : G →* ComplexGL m} {τ : G →* ComplexGL n}
    {W : Type w} (basis : W ↪ IrreducibleBasis.{u,0} G) {b c : W},
    (matrixObject ρ).IsIrreducible → (matrixObject τ).IsIrreducible →
    matrixConstituents ρ = {basis b} → matrixConstituents τ = {basis c} →
    ((∃ (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ),
      A * B = 1 ∧ B * A = 1 ∧ ∀ g, A * (ρ g).val = (τ g).val * A) ↔ c = b)

end Langlands.Endoscopy.CoTempered
