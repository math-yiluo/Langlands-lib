import Langlands.Representation.RealReductive.Instances.Similitude
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# The split-rank bound for Harris similitudes

The real Harris similitude group with its signature charts has split rank at
most one after removing the central split Lie algebra.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]

/-- The real group `harrisSimilitude D C` has split rank at most one for every central simple
unitary datum and Harris signature chart. -/
def HarrisSimilitudeSplitRankOneStatement : Prop :=
  ∀ {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ),
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).HasSplitRankAtMostOne

end Langlands.RealReductive
