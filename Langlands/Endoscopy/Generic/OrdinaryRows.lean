import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Ordinary orbital sums on a single chart at every scale -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered MulAction BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe h f x b r

/-- Equivalence of the transporter equations for two points inside a chart. -/
def ConjugacyChart {H : Type h} [Group H] [TopologicalSpace H]
    {X : Type x} [TopologicalSpace X] [MulAction H X] (e : OpenPartialHomeomorph X H) : Prop :=
  ∀ x ∈ e.source, ∀ y ∈ e.source, ∀ j : H, j⁻¹ * e x * j = e y ↔ j⁻¹ • x = y

/-- Weighted ordinary orbital sums, with the weights and representatives of
an identity-twist datum and its original quotient measures. -/
def ordinarySum {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {I : Type b}
    (T : TwistedTransferDatum.{h,b,r} H (MonoidHom.id H) I) (γ : I) (f : SchwartzBruhat H) : ℂ :=
  ∑ j, T.factor γ (T.rep γ j) * orbitalIntegral (T.rep γ j) (T.quotientMeasure (T.rep γ j)) f

/-- Construct group classes and inverse-dilated Lie rows for all representatives
meeting the chart. The group comparison holds on all tests supported there. -/
def OrdinaryRowsStatement : Prop :=
  ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MulAction H X] [ContinuousSMul H X]
    [SMulCommClass H F X] (e : OpenPartialHomeomorph X H) (d : ℕ)
    {I : Type b} (T : TwistedTransferDatum.{h,b,r} H (MonoidHom.id H) I),
    ConjugacyChart e → T.IsNormalized ν →
    (∀ γ j v, v ∈ e.source → IsTwistedConjugate ⊤ (MonoidHom.id H) (T.rep γ j) (e v) →
      IsClosed (orbit H v)) →
    ∃ R : Fˣ → I → OrbitRow ν X,
      (∀ t γ, let A := R t γ
        ∃ (idx : Fin A.count ↪ T.Rep γ) (c : A.Classes),
          (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ e.source,
            IsTwistedConjugate ⊤ (MonoidHom.id H) (T.rep γ j) (e v)) ∧
          (∀ k, let y := T.rep γ (idx k)
            let v := t ^ 2 • (A.term k).x
            v ∈ e.source ∧ (c k).γ = e v ∧ (c k).InChartAt e d t ∧
            (c k).weight = T.factor γ y ∧
            (∀ x, t ^ 2 • x ∈ e.source → (x ∈ orbit H (A.term k).x ↔
              IsTwistedConjugate ⊤ (MonoidHom.id H) y (e (t ^ 2 • x)))) ∧
            ∀ f : SchwartzBruhat H, (c k).integral f = orbitalIntegral y (T.quotientMeasure y) f) ∧
          ∀ f : SchwartzBruhat H, Function.support f ⊆ e.target →
            ordinarySum T γ f = A.groupValue c f) ∧
      ∀ rank, Module.finrank F X = d + rank → ∀ t : Fˣ, ∀ φ f,
        InChart e (regularDilation d t φ) f → ∀ γ,
          ordinarySum T γ f = ((dilationRadius t ^ 2) ^ rank)⁻¹ * (R t γ).value φ

end Langlands.Endoscopy.Generic
