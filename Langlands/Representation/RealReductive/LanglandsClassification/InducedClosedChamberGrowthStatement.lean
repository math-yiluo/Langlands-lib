import Langlands.Representation.RealReductive.LanglandsClassification.Data
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-!
# Induced coefficient growth on a closed minimal chamber

The spherical majorant for normalized induction bounds its Harish–Chandra
matrix coefficients along a minimal split ray with a fixed right translate.
-/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Standard position relative to a minimal pair means inclusion of the
split part and reverse inclusion of the parabolic subgroup. -/
def ParabolicPair.IsStandardIn (P P₀ : ParabolicPair R) : Prop :=
  P.splitPart ≤ P₀.splitPart ∧ P₀.parabolicSubgroup ≤ P.parabolicSubgroup

/-- The upper exponential growth rate of an induced coefficient on a
closed positive minimal ray is at most the extended real inducing
parameter minus the minimal half-sum of roots. -/
def InducedClosedChamberGrowthStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    P.IsStandardIn P₀ → IsLanglandsData P σ ν →
    ∀ a : P.splitPart, (∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re) →
    let π := P.normalizedInduction σ ν
    ∀ (x y : harishChandraSpace R π.toFrechet) (g : G) (H : P₀.splitPart),
      (∀ α ∈ P₀.positiveRoots, 0 ≤ α H) →
      ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
        ‖Complex.exp (-(t : ℂ) * ((traceForm (a : 𝔸) (H : 𝔸) - P₀.rho H + ε : ℝ) : ℂ)) *
          @inner ℂ π.Space _ y.val (π.action ((P₀.splitPartExp (t • H) : G) * g) x.val)‖ ≤ C

end Langlands.RealReductive
