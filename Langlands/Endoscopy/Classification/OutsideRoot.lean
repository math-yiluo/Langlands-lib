import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-! # Detecting a nonzero outside distribution on a convolution square -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
namespace Langlands.Endoscopy.Classification
universe l

/-- A space of admissible roots on the complementary adelic factor and
an ambient test space containing the convolution products. -/
structure OutsideSpace {Y : Type l} [Group Y] [MeasurableSpace Y] (μ : Measure Y) where
  roots : Submodule ℂ (Y → ℂ)
  tests : Submodule ℂ (Y → ℂ)
  integrable : ∀ f : roots, Integrable f.val μ
  mixed : ∀ (f g : roots) (z : Y), Integrable (fun y => conj (f.val y⁻¹) * g.val (y⁻¹ * z)) μ
  closed : ∀ f g : roots, (fun z => ∫ y, conj (f.val y⁻¹) * g.val (y⁻¹ * z) ∂μ) ∈ tests

namespace OutsideSpace
variable {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y} (S : OutsideSpace μ)

/-- Convolution of the involution of the first function with the second. -/
def cross (f g : S.roots) : S.tests :=
  ⟨fun z => ∫ y, conj (f.val y⁻¹) * g.val (y⁻¹ * z) ∂μ, S.closed f g⟩

/-- Complex span of all mixed products inside the chosen test space. -/
def products : Submodule ℂ S.tests :=
  Submodule.span ℂ (Set.range fun p : S.roots × S.roots => S.cross p.1 p.2)

end OutsideSpace

/-- A linear distribution detects some mixed product combination precisely
when it detects one square. No symmetry of the distribution is required. -/
def OutsideRootStatement : Prop :=
  ∀ {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y} (S : OutsideSpace μ)
    (Λ : S.tests →ₗ[ℂ] ℂ), (∃ t ∈ S.products, Λ t ≠ 0) ↔ ∃ u : S.roots, Λ (S.cross u u) ≠ 0

end Langlands.Endoscopy.Classification
