import Langlands.Ngo.Support.SupportEstimate
import Langlands.Geometry.Perverse.SimpleStratum

/-! # Ordinary sheaf at the generic degree of a simple support -/

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

/-- The negative support dimension detects the simple factor. On an ambient
open the ordinary sheaf in this degree is the closed direct image of a
nonzero local system, with the indicated exact locus of nonzero fibres. -/
def GenericSupportStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (T : Heart ℓ X) [Simple T],
    ∃ z : ℕ, topologicalKrullDim (closedSupport ℓ T.obj) = (z : ℕ∞) ∧
      GenericSupportForm ℓ T z

end Langlands.Ngo.Support
