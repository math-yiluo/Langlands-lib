import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights

/-! # The real block Lie action in fixed compact coordinates -/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie action at `t`, expressed on the induction at `s` by keeping the
compact restriction fixed. -/
def transportedInducedLie {N : ℕ} (B : BlockShape N) (π : Blocks ℝ B)
    (s t : Fin B.length → ℂ) :
    (ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) ℝ) →ₗ[ℂ] Module.End ℂ (inducedKFinite π s) where
  toFun X := (changeExponents B π t s).comp ((inducedLie π t X).comp (changeExponents B π s t))
  map_add' X Y := by
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c X := by
    rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul]
    rfl

/-- In fixed compact coordinates the Lie action is affine in the inducing exponents. -/
def CompactExponentTransportStatement : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B) (s d : Fin B.length → ℂ) (z : ℂ)
    (X : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) ℝ),
    transportedInducedLie B π s (s + z • d) X =
      ((1 - z) • (inducedLie π s).toLinearMap + z • transportedInducedLie B π s (s + d)) X

end Langlands.NormalizedIntertwining.Archimedean
