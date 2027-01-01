import Langlands.Endoscopy.Classification.OutsideTensor

/-! # Generating complementary test spaces by finite local tensors -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace Langlands.Endoscopy.Classification
universe g k l

namespace OutsideCoordinates
variable {Y : Type k} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type l} [Group Z] [MeasurableSpace Z] {ν : Measure Z}
    {I : Type} [Fintype I] {H : I → LocalGroup.{g}} (A : OutsideCoordinates H μ ν)
    (T : OutsideSpace ν)

/-- Vary the finite tests independently of the remaining root. -/
def rootSpan : Submodule ℂ (Y → ℂ) :=
  Submodule.span ℂ {f | ∃ (t : ∀ i, (H i).IdentityTest) (b : T.roots), f = A.tensor t b.val}

/-- Only products of remaining roots and their linear combinations are
needed in the last coordinate of the test generators. -/
def testSpan : Submodule ℂ (Y → ℂ) :=
  Submodule.span ℂ {f | ∃ (t : ∀ i, (H i).IdentityTest) (b : T.tests),
    b ∈ T.products ∧ f = A.tensor t b.val}

end OutsideCoordinates

/-- Both spans form an outside space, admitting normalized indicators at
all levels in the finite coordinates. -/
def OutsideSpanStatement : Prop :=
  ∀ {Y : Type k} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type l} [Group Z] [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
    {I : Type} [Fintype I] {H : I → LocalGroup.{g}} [∀ i, SigmaFinite (H i).haar]
    (A : OutsideCoordinates H μ ν) (T : OutsideSpace ν),
    ∃ S : OutsideSpace μ, S.roots = A.rootSpan T ∧ S.tests = A.testSpan T ∧
      ∀ U, A.Admits S T U

end Langlands.Endoscopy.Classification
