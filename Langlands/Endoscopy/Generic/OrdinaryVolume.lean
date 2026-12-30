import Langlands.Endoscopy.Generic.OrdinaryRows
import Langlands.Endoscopy.Tempered.FrameMassStatement

/-! # One ordinary transfer term in measured stabilizer coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange MulAction
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe h x v f

/-- Local volumes on a centralizer, expressed after transporting by `p`
to the coordinates of the Lie stabilizer. -/
def OrdinaryCentralizerMass {H : Type h} [Group H] [MeasurableSpace H]
    {X : Type x} {V : Type v} [Zero V] [TopologicalSpace V] [MeasurableSpace V]
    {y : H} (M : Measure (twistedCentralizer (MonoidHom.id H) y)) (p : H)
    (e : X → H) (C : V → X) (db : Measure V) (b : ℂ) : Prop :=
  ∃ W ∈ 𝓝 (0 : V), ∀ S ⊆ W, IsOpen S → IsCompact S →
    (M.real {u | p⁻¹ * u.val * p ∈ (e ∘ C) '' S} : ℂ) = b * (db.real S : ℂ)

/-- The ratio of the two local masses accounts for the full discrepancy
of the quotient integrals in an ordinary conjugacy chart. -/
def OrdinaryVolumeStatement : Prop :=
  ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure]
    {X : Type x} [TopologicalSpace X] [T2Space X] [MulAction H X] [ContinuousSMul H X]
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [AddCommGroup X] [Module F X] [SMulCommClass H F X]
    {V : Type v} [Zero V] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
    [TotallyDisconnectedSpace V] [MeasurableSpace V]
    (e : OpenPartialHomeomorph X H) (A : OrbitTerm μ X) (t : Fˣ) (d : ℕ)
    (y p : H) (M : Measure (twistedCentralizer (MonoidHom.id H) y))
    (q : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) y)))
    (C : V → X) (db : Measure V) [db.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts db]
    (a b : ℂ), ConjugacyChart e → t ^ 2 • A.x ∈ e.source → p⁻¹ * y * p = e (t ^ 2 • A.x) →
    IsCentralizerNormalized (MonoidHom.id H) y μ M q →
    A.FrameMass e C db a → OrdinaryCentralizerMass M p e C db b →
    ∃ c : A.GroupClass, c.γ = e (t ^ 2 • A.x) ∧ c.InChartAt e d t ∧
      ∀ f : SchwartzBruhat H, a * c.integral f = b * orbitalIntegral y q f

end Langlands.Endoscopy.Generic
