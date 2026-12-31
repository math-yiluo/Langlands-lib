import Langlands.Endoscopy.Generic.OrdinaryVolume
import Langlands.Endoscopy.Generic.TwistedIsolation

/-! # A fixed ordinary orbital row along contracting square rays -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered BaseChange TraceFormula Filter
open scoped _root_.Topology

universe h x v f i r

/-- The group weight times the Lie stabilizer mass equals the dilated
Lie weight times the transported centralizer mass. Coordinates can vary
from one rational class to another. -/
def OrdinaryWeight {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {μ : Measure H}
    {X : Type x} [TopologicalSpace X] [MulAction H X]
    (e : X → H) (A : OrbitTerm μ X) {y : H} (p : H)
    (M : Measure (twistedCentralizer (MonoidHom.id H) y)) (w δ : ℂ) : Prop :=
  ∃ (V : Type v) (_ : Zero V) (_ : TopologicalSpace V) (_ : T2Space V)
    (_ : LocallyCompactSpace V) (_ : TotallyDisconnectedSpace V) (_ : MeasurableSpace V)
    (C : V → X) (db : Measure V) (_ : db.IsOpenPosMeasure) (_ : IsFiniteMeasureOnCompacts db)
    (a b : ℂ), a ≠ 0 ∧ A.FrameMass e C db a ∧ OrdinaryCentralizerMass M p e C db b ∧
      w * a = δ * A.weight * b

/-- For a prescribed bijection of rational classes at each sufficiently
late scale, local volume and weight identities imply the ordinary orbital
formula for every fixed test along the ray. -/
def OrdinaryRayRowsStatement : Prop :=
  ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure]
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MulAction H X] [ContinuousSMul H X]
    [SMulCommClass H F X] (e : OpenPartialHomeomorph X H) (A : OrbitRow μ X)
    (d rank : ℕ) {I : Type i} (T : TwistedTransferDatum.{h,i,r} H (MonoidHom.id H) I)
    (γ : ℕ → I) (t : ℕ → Fˣ),
    0 ∈ e.source → ConjugacyChart e → Module.finrank F X = d + rank → T.IsNormalized μ →
    Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
    (∀ᶠ l in atTop, ∃ idx : Fin A.count ≃ T.Rep (γ l), ∀ j,
      let y := T.rep (γ l) (idx j)
      ∃ p : H, p⁻¹ * y * p = e (t l ^ 2 • (A.term j).x) ∧
        OrdinaryWeight.{h,x,v} e (A.term j) p (T.centralizerMeasure y)
          (T.factor (γ l) y) (dilationRadius (t l) ^ d)) →
    ∀ φ, ∀ᶠ l in atTop,
      ordinarySum T (γ l) (chartTransport e (regularDilation d (t l) φ)) =
        ((dilationRadius (t l) ^ 2) ^ rank)⁻¹ * A.value φ

end Langlands.Endoscopy.Generic
