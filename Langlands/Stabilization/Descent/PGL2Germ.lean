import Langlands.Stabilization.Descent.PGL2Involution
import Langlands.Analysis.Local.QuotientMeasure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Positive scalar averages and the neutral regular germ at the projective involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Langlands.QuotientIntegration Matrix MeasureTheory Filter
open scoped ContDiff Topology Matrix.Norms.Operator

namespace PGL2Involution

variable (k : Type) [NontriviallyNormedField k]

/-- Quotient by the full centralizer upstairs, hence by the neutral one downstairs. -/
abbrev Q := LeftQuotient (upstairs k)

def orbit (t : k) (h : t ^ 2 + 1 ≠ 0) (q : Q k) : GL2 k :=
  q.out⁻¹ * nearby k t h * q.out

def rootD (t : k) : ℝ := Real.sqrt ‖(4 : k) / (t ^ 2 + 1)‖

/-- Smoothness tested on the open set of real invertible matrices. -/
def RealSmooth (f : GL2 ℝ → ℝ) : Prop :=
  ∃ F : Matrix (Fin 2) (Fin 2) ℝ → ℝ, ContDiffOn ℝ ∞ F {A | A.det ≠ 0} ∧
    ∀ g : GL2 ℝ, F g.val = f g

/-- The same local test works on a whole neighbourhood. The unnormalized integral
uses one fixed measure on the neutral quotient throughout. -/
def LocalGerm (smooth : (GL2 k → ℝ) → Prop) : Prop :=
  letI := borel kˣ
  letI := borel (Q k)
  ∀ (dc : Measure kˣ) [dc.IsHaarMeasure] (ν : Measure (Q k))
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν],
    ∃ (φ : GL2 k → ℝ) (f : PGL2 k → ℝ) (J : k → ℝ),
      smooth φ ∧ HasCompactSupport φ ∧ (∀ g, 0 ≤ φ g) ∧ 0 < φ (M k) ∧
      smooth (f ∘ ProjGenLinGroup.mk) ∧
      (∃ C : Set (GL2 k), IsCompact C ∧ Function.support f ⊆ ProjGenLinGroup.mk '' C) ∧
      (∀ g : GL2 k, Integrable (fun c => φ (GeneralLinearGroup.scalar (Fin 2) c * g)) dc ∧
        f (ProjGenLinGroup.mk g) = ∫ c, φ (GeneralLinearGroup.scalar (Fin 2) c * g) ∂dc) ∧
      0 < f (epsilon k) ∧ 0 < J 0 ∧
      (∀ᶠ t in 𝓝 (0 : k), ∃ h : t ^ 2 + 1 ≠ 0,
        (∀ g : GL2 k, orbit k t h (Quotient.mk _ g) = g⁻¹ * nearby k t h * g) ∧
        (let Φ := fun c q => φ (GeneralLinearGroup.scalar (Fin 2) c * orbit k t h q)
         Integrable (Function.uncurry Φ) (dc.prod ν) ∧
         Integrable (fun q => f (ProjGenLinGroup.mk (orbit k t h q))) ν ∧
         (∫ c, ∫ q, Φ c q ∂ν ∂dc) = J t ∧
         (∫ q, f (ProjGenLinGroup.mk (orbit k t h q)) ∂ν) = J t)) ∧
      Tendsto J (𝓝 0) (𝓝 (J 0)) ∧
      Tendsto (fun t => rootD k t * J t) (𝓝 0) (𝓝 (‖(2 : k)‖ * J 0))

/-- The scalar quotient and the torus chart needed to interpret the limit. -/
def LocalChart : Prop :=
  (∃ e : Q k ≃ LeftQuotient (torus k),
    ∀ g : GL2 k, e (Quotient.mk _ g) = Quotient.mk _ (ProjGenLinGroup.mk g)) ∧
  (∀ U ∈ 𝓝 (0 : k), ∀ᶠ g in 𝓝[↑(upstairs k)] (M k),
    ∃ t ∈ U, ∃ h : t ^ 2 + 1 ≠ 0, ProjGenLinGroup.mk g = ProjGenLinGroup.mk (nearby k t h)) ∧
  (∀ᶠ t in 𝓝 (0 : k), ∃ h : t ^ 2 + 1 ≠ 0, nearby k t h ∈ upstairs k)

end PGL2Involution

open PGL2Involution

/-- A positive neutral orbital integral obtained by scalar averaging, at every place. -/
def PGL2GermStatement : Prop :=
  (LocalChart ℝ ∧ LocalGerm ℝ RealSmooth) ∧
  ∀ (p : ℕ) [Fact p.Prime], LocalChart ℚ_[p] ∧ LocalGerm ℚ_[p] IsLocallyConstant

end Langlands.Stabilization.Descent
