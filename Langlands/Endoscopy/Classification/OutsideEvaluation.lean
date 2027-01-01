import Langlands.Endoscopy.Classification.OutsideSpan

/-! # Evaluation of products of local distributions on the complementary test span -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis
universe g k l

/-- The local values are restrictions of one linear form on the full test space. -/
def LocalGroup.LinearValue (H : LocalGroup.{g}) (D : H.IdentityTest → ℂ) : Prop :=
  ∃ d : SchwartzBruhat H.X →ₗ[ℂ] ℂ, ∀ f : H.IdentityTest, d f.val = D f

namespace OutsideCoordinates
variable {Y : Type k} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type l} [Group Z] [MeasurableSpace Z] {ν : Measure Z}
    {I : Type} [Fintype I] {H : I → LocalGroup.{g}} (A : OutsideCoordinates H μ ν)

/-- The points needed for evaluation include all products of identity
coordinates with arbitrary points of the remaining group. -/
def Covers : Prop :=
  ∀ (x : ∀ i, (H i).identity.toSubgroup) (z : Z),
    ∃ y, A.coord y = (fun i => (x i).val, z)

/-- Prescribe values on all generators of the test span. -/
def Evaluates (S : OutsideSpace μ) (T : OutsideSpace ν) (Λ : S.tests →ₗ[ℂ] ℂ)
    (D : ∀ i, (H i).IdentityTest → ℂ) (L : T.tests →ₗ[ℂ] ℂ) : Prop :=
  ∀ (t : ∀ i, (H i).IdentityTest) (b : T.tests), b ∈ T.products →
    ∀ s : S.tests, s.val = A.tensor t b.val → Λ s = (∏ i, D i (t i)) * L b

end OutsideCoordinates

/-- Existence and uniqueness of the linear form with the prescribed product
values, in the actual span of functions. -/
def OutsideEvaluationStatement : Prop :=
  ∀ {Y : Type k} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type l} [Group Z] [MeasurableSpace Z] {ν : Measure Z}
    {I : Type} [Fintype I] {H : I → LocalGroup.{g}}
    (A : OutsideCoordinates H μ ν) (S : OutsideSpace μ) (T : OutsideSpace ν),
    A.Covers → S.tests = A.testSpan T →
    ∀ (D : ∀ i, (H i).IdentityTest → ℂ) (L : T.tests →ₗ[ℂ] ℂ),
      (∀ i, (H i).LinearValue (D i)) →
      ∃! Λ, A.Evaluates S T Λ D L

end Langlands.Endoscopy.Classification
