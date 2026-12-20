import WeilConjectures.DeligneLaumon.Reduction.Weights
import WeilConjectures.WeilSheaf.LisseLocus

/-! # Generic purity from a filtration by pure Weil sheaves -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- After shrinking to a dense open, every further open restriction of a
mixed sheaf which is irreducible lisse is punctually pure. The isomorphism
allows one to work with the cohomology sheaf of a restricted complex. -/
def GenericLissePurityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsReduced X]
    (F : WeilSheaf k ℓ X) (w : ℝ), F.IsMixedOfWeightsAtMost ι w →
    ∃ U : X.Opens, Dense (U : Set X) ∧ ∀ V : X.Opens, V ≤ U →
      ∀ (L : WeilSheaf k ℓ V), ((WeilSheaf.upperStar V.ι).obj F ≅ L) →
        L.IsIrreducibleLisse → ∃ v : ℝ, v ≤ w ∧ L.IsPunctuallyPureOfWeight ι v

end Langlands.Geometry.Perverse
