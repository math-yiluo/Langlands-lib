import Langlands.Geometry.Perverse.GenericLissity

/-! # The middle support condition for a complex with lisse cohomology -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- On an irreducible scheme of dimension `d` over a field, the middle upper
bound on a complex with lisse cohomology is the ordinary bound lowered by `d`. -/
def LisseSupportBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] (ℓ : ℕ) [Fact ℓ.Prime]
    (X : Over (Spec (.of F))) [IrreducibleSpace X.left] (d : ℕ),
    topologicalKrullDim X.left = (d : ℕ∞) →
    ∀ (K : Db ℓ X.left), LisseCohomology ℓ K →
    ∀ n : ℤ, le ℓ X.left n K ↔ K.obj.IsLE (n - d)

end Langlands.Geometry.Perverse
