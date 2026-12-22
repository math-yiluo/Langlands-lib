import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # The real map of a regular auxiliary sum -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Local.Weighted

/-- The map `D` on p. 723 of MW VI.6.10, using orthogonal representatives of the
quotients, with the global spaces `A` and `G` already embedded diagonally. -/
def descentPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G A M R L : Submodule ℝ E) :
    (A ⊓ Gᗮ : Submodule ℝ E) →ₗ[ℝ] (M ⊓ Rᗮ : Submodule ℝ E) × Lᗮ :=
  (((M ⊓ Rᗮ : Submodule ℝ E).orthogonalProjectionOnto.toLinearMap).prod
    Lᗮ.orthogonalProjectionOnto.toLinearMap).comp (A ⊓ Gᗮ).subtype

/-- The real isomorphism criterion and uniqueness of the common upper space
in MW VI.6.10 (7)–(11). -/
def DescentAlignmentStatement : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (G A M R L : Submodule ℝ E), G ≤ A → A ≤ M → R ≤ M → G ≤ R ⊓ L →
    (Function.Bijective (descentPair G A M R L) ↔
      A ⊓ (R ⊓ L) = G ∧ A ⊔ (R ⊓ L) = M ∧ R ⊔ L = ⊤) ∧
    ∀ Z : Submodule ℝ E, G ≤ Z → Z ≤ R ⊓ L →
      (DescentComplementary G M A Z ∧ DescentComplementary Z ⊤ R L ↔
        Function.Bijective (descentPair G A M R L) ∧ Z = R ⊓ L)

end Langlands.Stabilization.Descent
