import Langlands.Endoscopy.Tempered.ChartTransferStatement
import Langlands.BaseChange.CompactCentralizerNormalization

/-! # Comparing rational classes on a conjugacy chart -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration BaseChange MulAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g i j

/-- The quotient measure comes from assigning volume one to the largest
compact open subgroup of the stabilizer. -/
def OrbitTerm.UnitVolume {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    {Y : Type} [TopologicalSpace Y] [MulAction G Y] (X : OrbitTerm μ Y) : Prop :=
  let S := stabilizer G X.x
  ∃ (k : HasLargestCompactOpenSubgroup S) (_ : k.haar.IsMulRightInvariant)
    (ν : Measure (LeftQuotient S)),
    IsCompatible S μ k.haar ν ∧ X.quotientMeasure = ⟨S, _, ν⟩

/-- Identify a pair of measured rows by checking the unions of their orbits
inside the chart and the weights there. Every orbit must meet the chart. -/
def ChartClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} (T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I)
    {Y : Type} [TopologicalSpace Y] [AddCommGroup Y] [Module F Y] [MulAction G Y]
    [SMulCommClass G F Y] (e : OpenPartialHomeomorph Y G) (d : ℕ) (γ : I) (t : Fˣ)
    (A : OrbitRow μ Y),
    ConjugacyChart e → T.IsNormalized μ →
    (∀ i, (A.term i).UnitVolume) →
    (∀ j, ∃ k : HasLargestCompactOpenSubgroup
      (twistedCentralizer (MonoidHom.id G) (T.rep γ j)), T.centralizerMeasure (T.rep γ j) = k.haar) →
    (∀ i i' (g : G), g⁻¹ • (A.term i).x = (A.term i').x → i = i') →
    (∀ j j' (g : G), g⁻¹ * T.rep γ j * g = T.rep γ j' → j = j') →
    (∀ i, ∃ u : G, t ^ 2 • (u⁻¹ • (A.term i).x) ∈ e.source) →
    (∀ j, ∃ v : G, v⁻¹ * T.rep γ j * v ∈ e.target) →
    (∀ x ∈ e.source, (∃ i, ∃ u : G, t ^ 2 • (u⁻¹ • (A.term i).x) = x) ↔
      ∃ j, ∃ v : G, v⁻¹ * T.rep γ j * v = e x) →
    (∀ i j (u v : G), t ^ 2 • (u⁻¹ • (A.term i).x) ∈ e.source →
      e (t ^ 2 • (u⁻¹ • (A.term i).x)) = v⁻¹ * T.rep γ j * v →
      T.factor γ (T.rep γ j) = dilationRadius t ^ d * (A.term i).weight) →
    ChartRows.Corresponds T e d γ t A

end Langlands.Endoscopy.Tempered
