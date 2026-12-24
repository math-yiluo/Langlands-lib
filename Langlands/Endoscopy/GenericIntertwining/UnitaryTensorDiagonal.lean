import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals

/-! # Triangular diagonals with exchange of the tensor factors -/

namespace Langlands.Endoscopy.GenericIntertwining

open Parameter ClassicalReflection ArtinBlocks Matrix

/-- The ordinary tensor action and the tensor action exchanging the two
factors, written on square matrices in the flattening coordinates. -/
def UnitaryTensorDiagonalStatement : Prop :=
  ∀ {m : ℕ} (A B : ComplexGL m) (X : ComplexGL (m*m)),
    ((∀ Z : Sq (Fin m), flatten m m (A.val * Z * B.val.transpose) = X.val *ᵥ flatten m m Z) →
      ∀ {ι κ : Type} (u : ι → ℂ) (v : κ → ℂ), IndexedDiagonal A u → IndexedDiagonal B v →
        IndexedDiagonal X (fun p : ι × κ => u p.1 * v p.2)) ∧
    ∀ δ : ℂ,
      (∀ Z : Sq (Fin m), flatten m m (A.val * (δ • Z.transpose) * B.val.transpose) =
        X.val *ᵥ flatten m m Z) →
      ∀ {ι : Type} [LinearOrder ι] (t : ι → ℂˣ),
        IndexedDiagonal (A * B) (fun i => (t i : ℂ) ^ 2) →
        IndexedDiagonal X (fun p : ι × ι =>
          (t p.1 : ℂ) * (t p.2 : ℂ) * (if p.2 < p.1 then -δ else δ))

end Langlands.Endoscopy.GenericIntertwining
