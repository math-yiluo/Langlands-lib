import Langlands.Endoscopy.Weighted.PairedOrbit
import Langlands.Endoscopy.Weighted.TameOperator
import Langlands.Endoscopy.Weighted.ReductionHaar

/-! # The reduction mass of a graded label orbit -/

noncomputable section
open scoped TensorProduct NNReal
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- The possible integral inertia actions read from one representative of a label. -/
def labelInertia {D : BasedDatum} (S : Set D.I) {k : Type*} [Field k]
    (l : ToralLabel D (AlgebraicClosure k)) : Set (Module.End ℤ D.X) :=
  {a | ∃ (τ : TameOperator k) (w : leviWeyl D S), τ.gamma = 1 ∧
    changeLabel w.val τ.onGrade l = l ∧ w.val.toLinearMap = a}

/-- The rational fixed subspace defined over the residue coordinates. -/
def labelInertiaFixed {D : BasedDatum} (S : Set D.I) {k : Type*} [Field k]
    (l : ToralLabel D (AlgebraicClosure k)) : Submodule ℚ (ℚ ⊗[ℤ] D.X) :=
  ⨅ a : labelInertia S l, (a.val.baseChange ℚ).eqLocus LinearMap.id

/-- The reduction mass computed from the finite field and the list alone. -/
def labelMass {D : BasedDatum} (S : Set D.I) {k : Type*} [Field k] [Finite k]
    (l : ToralLabel D (AlgebraicClosure k)) : ℝ≥0 :=
  (Nat.card k : ℝ≥0) ^ (-(Module.finrank ℚ (labelInertiaFixed S l) : ℝ) / 2)

/-- Compute the mass on a chosen representative of the Levi orbit. -/
def labelOrbitMass {D : BasedDatum} {S : Set D.I} {k : Type*} [Field k] [Finite k]
    (z : LabelOrbit D S (AlgebraicClosure k)) : ℝ≥0 :=
  labelMass S (labelOrbit_surjective S z).choose

/-- Equivariance of the set of inertia matrices and of the fixed space,
and independence of the representative in the mass formula. -/
def LabelMassStatement {D : BasedDatum} (S : Set D.I) {k : Type*} [Field k] [Finite k]
    (l : ToralLabel D (AlgebraicClosure k)) : Prop :=
  (∀ w : leviWeyl D S,
    (∀ a ∈ labelInertia S l, ∃ b ∈ labelInertia S (weylLabel w.val l),
      b.comp w.val.toLinearMap = w.val.toLinearMap.comp a) ∧
    (labelInertiaFixed S l).map (w.val.baseChange ℤ ℚ _ _).toLinearMap =
      labelInertiaFixed S (weylLabel w.val l)) ∧
    labelOrbitMass (labelOrbit S l) = labelMass S l

end Langlands.Endoscopy.Weighted

