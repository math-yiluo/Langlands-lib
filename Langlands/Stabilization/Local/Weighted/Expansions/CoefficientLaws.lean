import Langlands.Stabilization.Local.Weighted.Expansions.Coefficient
import Langlands.Endoscopy.Weighted.LogGermRigidity

/-! # Projection and uniqueness of the tested logarithmic coefficient -/

open Filter Topology Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w w'

/-- The implication from test image containment in II.3.1 and the projection in II.3.2(i). -/
def TestProjectionStatement : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
    (D : Type v) [AddCommGroup D] [Module ℂ D]
    (T : Type w) [AddCommGroup T] [Module ℂ T]
    (T' : Type w') [AddCommGroup T'] [Module ℂ T']
    (r : T →ₗ[ℂ] Module.Dual ℂ D) (r' : T' →ₗ[ℂ] Module.Dual ℂ D),
    (LinearMap.range r ≤ LinearMap.range r' → testAnnihilator r' ≤ testAnnihilator r) ∧
    ∀ h : testAnnihilator r' ≤ testAnnihilator r,
      Function.Surjective (projectCoefficient V h) ∧
      ∀ (t : T) (t' : T'), r t = r' t' → ∀ x,
        testCoefficient V r (projectCoefficient V h x) t = testCoefficient V r' x t'

/-- Contraction by all tests for finite-dimensional coefficient spaces. -/
def TestInjectionStatement : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (D : Type v) [AddCommGroup D] [Module ℂ D]
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] Module.Dual ℂ D),
    Function.Injective (testCoefficient V r)

/-- Scalar equivalence after all tests detects equality of logarithmic tensors.
The admissible domains may involve additional roots. -/
def TestUniquenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 0 ∉ S → ∀ d : Torus F I → ℝ, IsRadius d →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝 1, d a ≤ B * coordinateRadius a) →
    ∀ S' ⊆ S, ∀ (n : ℕ) (J : Submodule ℤ (I → ℤ))
      (D : Type v) [AddCommGroup D] [Module ℂ D]
      (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] Module.Dual ℂ D)
      (x y : U F S' n J ⊗[ℂ] (D ⧸ testAnnihilator r)),
      (∀ t, GermEquivalent S d (testCoefficient (U F S' n J) r x t).val
        (testCoefficient (U F S' n J) r y t).val) ↔ x = y

/-- The annihilator and coefficient calculations. -/
def CoefficientLawsStatement : Prop :=
  TestProjectionStatement.{u,v,w,w'} ∧ TestInjectionStatement.{u,v,w} ∧
    TestUniquenessStatement.{u,v,w}

end Langlands.Stabilization.Local.Weighted.Expansions
