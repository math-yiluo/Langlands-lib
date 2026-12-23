import Langlands.Stabilization.Global.HeckeLocal
import Langlands.Analysis.OperatorTraceStatement

/-! # Cuspidal images of bounded type and separation by multipliers -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
universe i r k z y

namespace LocalFamily.Expansion.Rows

variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
  (R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P)

/-- A space of common trace functions supported on one Levi, realized on
compatible tests of one bounded type, also on the reference coordinate. -/
structure CuspidalImage (m : A.E) where
  bound : A.Bound
  functions : Submodule ℂ (R.Orbit → ℂ)
  support : ∀ φ ∈ functions, ∀ o : R.Orbit, o.1 ≠ m → φ o = 0
  common : ∀ φ ∈ functions, ∃ X : A.Fam, bound.Contains X ∧
    (∀ a, (R.basis m a).value (X.val m) = φ ⟨m, a⟩) ∧
    ∀ j, R.trace j X = φ (R.orbit j)

/-- Only points on the same Levi at which the initial function is nonzero
need to be distinguished by multipliers of the given space. -/
def Separates : Prop :=
  ∀ o : R.Orbit, ∃ (D : R.CuspidalImage o.1) (φ : R.Orbit → ℂ),
    φ ∈ D.functions ∧ φ o ≠ 0 ∧
    ∀ t : R.Orbit, t.1 = o.1 → t ≠ o → φ t ≠ 0 →
      ∃ μ : R.Orbit → ℂ, μ t ≠ μ o ∧ ∀ ψ ∈ D.functions, μ * ψ ∈ D.functions

end LocalFamily.Expansion.Rows

/-- Finite interpolation and bounded sections with singleton support on
the prescribed finite lists of reference orbits and occurrences. -/
def LocalCuspidalStatement : Prop :=
  OperatorTraceLinearityStatement.{y} →
  ∀ {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
    (R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P), R.Separates →
    (∀ o : R.Orbit, ∃ b : A.Bound, ∀ T : Finset R.Orbit, ∀ c : ℂ,
      ∃ X : A.Fam, b.Contains X ∧
        (∀ a, (⟨o.1, a⟩ : R.Orbit) ∈ T →
          (R.basis o.1 a).value (X.val o.1) = if (⟨o.1, a⟩ : R.Orbit) = o then c else 0) ∧
        ∀ j, R.orbit j ∈ T → R.trace j X = if R.orbit j = o then c else 0) ∧
    R.Interpolates ∧ R.Sections

end Langlands.Stabilization.Global
