import Langlands.Endoscopy.Generic.CompactFiber
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Raw twisted orbital integrals of a tensor push -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h

/-- Descent at a fixed-group representative with compatible centralizer measures,
and vanishing on twisted classes outside the domain of descent. -/
def TwistedOrbitalDescentStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (ν : Measure H) [ν.IsHaarMeasure]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (u : SchwartzBruhat G) (b : SchwartzBruhat H),
    Continuous θ → Continuous ι → TwistedFibers ν θ ι V δ P →
    (∀ (m : H), m ∈ V →
      let Z := twistedCentralizer θ.toMonoidHom (ι m)
      let C := twistedCentralizer (MonoidHom.id H) m
      ∀ (μZ : Measure Z) (νC : Measure C) (qG : Measure (LeftQuotient Z))
        (qH : Measure (LeftQuotient C)) (e : C ≃ₜ* Z),
        IsCentralizerNormalized θ.toMonoidHom (ι m) μ μZ qG →
        IsCentralizerNormalized (MonoidHom.id H) m ν νC qH →
        (∀ z : C, (e z).val = ι z.val) → MeasurePreserving e νC μZ →
        HasCompactSupport (twistedOrbitFunction (MonoidHom.id H) m b) →
        twistedOrbitalIntegral θ.toMonoidHom (ι m) qG (P u b) =
          (δ : ℂ)⁻¹ * (Distribution.ofMeasure μ u * orbitalIntegral m qH b)) ∧
    (∀ (y : G) (q : Measure (LeftQuotient (twistedCentralizer θ.toMonoidHom y))),
      (∀ m ∈ V, ¬IsTwistedConjugate ⊤ θ.toMonoidHom (ι m) y) →
      twistedOrbitalIntegral θ.toMonoidHom y q (P u b) = 0)

end Langlands.Endoscopy.Generic
