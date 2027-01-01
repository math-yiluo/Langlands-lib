import Langlands.Endoscopy.Classification.OutsideProduct
import Langlands.Endoscopy.Classification.OutsideMultipliers
import Langlands.Endoscopy.Classification.OutsideEvaluation

/-! # Constructing the complementary character at the shifted origin -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical
namespace Langlands.Endoscopy.Classification
open GlobalPacket.Exhaustion
universe u v w i g r o b a h j l

/-- The local finite hypotheses for detection, with linearity on the full
local test space before restriction to the identity subgroup. -/
def OutsidePlace.Source (p : OutsidePlace.{g}) : Prop :=
  p.group.LinearValue p.value ∧ (p.Single.{g,r} ∨ p.Bounded.{u,v,w,i,g,r,o,a} ∨
    p.Enlarged.{u,v,w,i,g,r,o,b,a})

/-- The remaining tests separate points off a subgroup fixing a unit vector
of one of the local actions. Trace class is needed initially only on roots. -/
structure OutsideSpace.TraceData {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {ν : Measure Z} (T : OutsideSpace ν) where
  K : Subgroup Z
  separates : T.SeparatesOff K
  J : Type j
  [finite : Fintype J]
  R : J → LocalAction.{h} Z
  j₀ : J
  fixed : ∀ k ∈ K, (R j₀).ρ k (R j₀).unit = (R j₀).unit
  traces : ∀ (i : J) (f : T.roots), IsTraceClass ((R i).act ν f.val)
  d : ℂ
  ne : d ≠ 0

attribute [instance] OutsideSpace.TraceData.finite

/-- Product values at the shifted origin, including all multiplicities in
the finite sum on the remaining places. -/
def OutsideCoordinates.Characters {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {ν : Measure Z} {I : Type} [Fintype I]
    (p : I → OutsidePlace.{g}) (A : OutsideCoordinates (fun i => (p i).group) μ ν)
    (S : OutsideSpace μ) (T : OutsideSpace ν) (D : T.TraceData.{h,j})
    (Λ : S.tests →ₗ[ℂ] ℂ) : Prop :=
  ∀ (t : ∀ i, (p i).group.IdentityTest) (b : T.tests), b ∈ T.products →
    ∀ s : S.tests, s.val = A.tensor t b.val →
      Λ s = (∏ i, (p i).value (t i)) * (D.d * ∑ i, operatorTrace ((D.R i).act ν b.val))

/-- Construct the character on the entire tensor span and certify its
factorization at the shifted origin. -/
def OutsideCharacterStatement : Prop :=
  OutsideMultipliersStatement → OutsideEvaluationStatement.{g,l,0} →
  ∀ {Y : Type l} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [MeasurableMul₂ Z] [MeasurableInv Z]
    {ν : Measure Z} [ν.IsHaarMeasure] [SigmaFinite ν] [ν.IsInvInvariant]
    {I : Type} [Fintype I] (p : I → OutsidePlace.{g}) [∀ i, SigmaFinite (p i).group.haar]
    (A : OutsideCoordinates (fun i => (p i).group) μ ν) (S : OutsideSpace μ)
    (T : OutsideSpace ν) (D : T.TraceData.{h,j}),
    A.Covers → S.tests = A.testSpan T → A.Admits S T (fun i => (p i).level) →
    (∀ i₀, (p i₀).Source.{u,v,w,i,g,r,o,b,a}) →
    ∃ Λ, A.Characters p S T D Λ ∧ S.FactoredOrigin.{u,v,w,i,g,r,o,b,a,h,j,l} Λ

end Langlands.Endoscopy.Classification
