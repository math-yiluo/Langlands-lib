import Langlands.Geometry.Perverse.Basic
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.StalkZeroLocus

/-! # Geometric evaluation and support of constructible internal modules -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.Geometry.Perverse

/-- Evaluation at the fixed algebraic closure of the residue field is exact.
On constructible modules, it detects vanishing at all geometric points above `x`. -/
def GeometricEvaluationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (x : X),
    PreservesFiniteLimits (fiber ℓ X x) ∧
    (∀ S : ShortComplex (Modules ℓ X), S.ShortExact → (S.map (fiber ℓ X x)).ShortExact) ∧
    ∀ M : Modules ℓ X, ProEtale.IsConstructibleModuleObject (coeff ℓ X) M →
      (IsZero ((fiber ℓ X x).obj M) ↔ x ∈ ProEtale.CondensedRing.stalkZeroLocus ℓ M)

end Langlands.Geometry.Perverse
