import Langlands.Ngo.Support.ProperCup
import WeilConjectures.SixFunctors.ProEtale.Adic.ConstantCohomologicalDimension

/-! # The pro-étale cohomology groups underlying the cup ring -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Ngo.Support

/-- Comparison with the cohomology of the underlying abelian sheaf, and
vanishing above twice a dimension bound over a separably closed field. -/
def CupCohomologyStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    (∀ q : ℕ, Nonempty (cupGroup ℓ X (q : ℤ) ≃+ Sheaf.H (adicConstantSheafAb ℓ X.left) q)) ∧
    (IsSepClosed K → ∀ d : ℕ, topologicalKrullDim X.left ≤ (d : WithBot ℕ∞) →
      ∀ i > 2 * (d : ℤ), Subsingleton (cupGroup ℓ X i))

end Langlands.Ngo.Support
