import Langlands.Representation.RealReductive.Parabolic

/-! # Strict positivity of the parabolic half-sum and uniform shifts -/

noncomputable section

open Filter Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For an arbitrary parabolic pair the half-sum is strictly positive on
the trace duals of positive roots. Its determinant shifts move compact sets
with arbitrary imaginary translates uniformly past any chamber threshold. -/
def ParabolicRhoStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} (P : ParabolicPair R),
    (∀ α ∈ P.positiveRoots, ∃ H, P.IsTraceDual α H ∧ 0 < P.rho H) ∧
    ∀ (C : Set P.ComplexDual), IsCompact C → ∀ c : ℝ,
      ∀ᶠ j : ℕ in atTop, ∀ ν ∈ C, ∀ η : P.ComplexDual, (∀ H, (η H).re = 0) →
        ν + η + ParabolicPair.ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho) ∈
          P.positiveConeTranslate c

end Langlands.Stabilization.Local.WeightedReal
