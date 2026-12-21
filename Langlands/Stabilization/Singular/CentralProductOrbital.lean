import Langlands.Stabilization.Singular.CentralProductQuotient

/-! # Orbital integration with a central coordinate -/

universe u v

namespace Langlands.Stabilization.Singular

open MeasureTheory MeasureTheory.Measure BaseChange TraceFormula QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

/-- A central coordinate contributes its test value, with compatible product measures
when the ambient and centralizer measures agree on the central factor. -/
def CentralProductOrbitalStatement : Prop :=
  ∀ (G : Type u) (H : Type v) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [SecondCountableTopology G]
    (x : G) (y : H), y ∈ Subgroup.center H →
    ∀ (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))) [SFinite ν],
      (∀ (f : G → ℂ) (g : H → ℂ),
        orbitalIntegral (x, y) (centralProductQuotient x y ν) (fun p => f p.1 * g p.2) =
          orbitalIntegral x ν f * g y) ∧
      ∀ [SecondCountableTopology H] [T2Space G] [T2Space H]
        [LocallyCompactSpace G] [LocallyCompactSpace H]
        [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
        (μ : Measure G) (μH : Measure H) [IsHaarMeasure μ] [IsHaarMeasure μH]
        (ρ : Measure (twistedCentralizer (MonoidHom.id G) x))
        (σ : Measure (twistedCentralizer (MonoidHom.id H) y))
        [IsHaarMeasure ρ] [IsHaarMeasure σ] [SigmaFinite ρ] [SigmaFinite σ]
        [IsMulRightInvariant ρ] [IsMulRightInvariant σ],
        IsCompatible (twistedCentralizer (MonoidHom.id G) x) μ ρ ν → σ.map Subtype.val = μH →
        let μC := twistedCentralizerProductMeasure (ContinuousMulEquiv.refl (G × H))
            (MonoidHom.id G) (MonoidHom.id H) (MonoidHom.id (G × H))
            (fun _ => rfl) (x, y) ρ σ
        ∃ (_ : IsMulRightInvariant μC),
          IsCompatible (twistedCentralizer (MonoidHom.id (G × H)) (x, y)) (μ.prod μH) μC
            (centralProductQuotient x y ν)

end Langlands.Stabilization.Singular
