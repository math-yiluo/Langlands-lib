import Langlands.Ngo.Counting.GeometricCompact

/-! # Upper bound on compact cohomology of a geometric fibre -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.Ngo.Counting

namespace Langlands.Ngo.Support

/-- The fibrewise degree bound used in the upper estimate for occurrences.
It needs neither smoothness nor purity of the fibre. -/
def CompactCeilingStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ),
    topologicalKrullDim X.left ≤ (d : ℕ∞) →
    ∀ i : ℤ, 2 * (d : ℤ) < i → Subsingleton (compactGroup ℓ X i)

end Langlands.Ngo.Support
