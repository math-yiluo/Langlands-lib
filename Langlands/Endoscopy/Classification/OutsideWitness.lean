import Langlands.Endoscopy.Classification.OutsideCharacter

/-! # A common complementary square from comparisons on pure generators -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical
namespace Langlands.Endoscopy.Classification
universe u v w i g r o b a h j l k

/-- A comparison on a pure tensor with a remaining square only prescribes
one coordinate of the vector of outside factors. -/
def OutsideCoordinates.SquareValues {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {ν : Measure Z} {I : Type} [Fintype I]
    (p : I → OutsidePlace.{g}) (A : OutsideCoordinates (fun i => (p i).group) μ ν)
    (S : OutsideSpace μ) (T : OutsideSpace ν) (D : T.TraceData.{h,j})
    {C : Type k} [Zero C] (V : Submodule ℂ (S.tests × (C → ℂ))) : Prop :=
  ∀ (t : ∀ i, (p i).group.IdentityTest) (f : T.roots) (s : S.tests),
    s.val = A.tensor t (T.cross f f).val → ∃ O : C → ℂ, (s,O) ∈ V ∧
      O 0 = (∏ i, (p i).value (t i)) * (D.d * ∑ i, operatorTrace ((D.R i).act ν (T.cross f f).val))

/-- Lift the chosen nonzero square through any linear relation containing
suitable pure pairs. The other coordinates require no linearity hypotheses. -/
def OutsideWitnessStatement : Prop :=
  OutsideCharacterStatement.{u,v,w,i,g,r,o,b,a,h,j,l} →
  OutsideMultipliersStatement → OutsideEvaluationStatement.{g,l,0} →
  OutsideProductStatement.{u,v,w,i,g,r,o,b,a,h,j,l} →
  OutsideRootStatement.{0} → OutsideRootStatement.{l} →
  ∀ {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [MeasurableMul₂ Z] [MeasurableInv Z]
    {ν : Measure Z} [ν.IsHaarMeasure] [SigmaFinite ν] [ν.IsInvInvariant]
    {I : Type} [Fintype I] (p : I → OutsidePlace.{g}) [∀ i, SigmaFinite (p i).group.haar]
    (A : OutsideCoordinates (fun i => (p i).group) μ ν) (S : OutsideSpace μ)
    (T : OutsideSpace ν) (D : T.TraceData.{h,j}),
    A.Covers → S.tests = A.testSpan T → A.Admits S T (fun i => (p i).level) →
    (∀ i₀, (p i₀).Source.{u,v,w,i,g,r,o,b,a}) →
    ∃ (Λ : S.tests →ₗ[ℂ] ℂ) (u₀ : S.roots), A.Characters p S T D Λ ∧ Λ (S.cross u₀ u₀) ≠ 0 ∧
    ∀ {C : Type k} [Zero C] (V : Submodule ℂ (S.tests × (C → ℂ))), A.SquareValues p S T D V →
      ∀ s : S.tests, ∃ O : C → ℂ, (s,O) ∈ V ∧ O 0 = Λ s

end Langlands.Endoscopy.Classification
