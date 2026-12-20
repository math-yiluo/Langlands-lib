import Langlands.Endoscopy.GenericIntertwining.WeylProduct

/-! # A Weyl integral restricted to a selected induction -/

noncomputable section

open MeasureTheory Topology

namespace Langlands.Endoscopy.GenericIntertwining

open Induction

universe g r v

/-- Nonvanishing after a pointwise inclusion from a coarser induction.
The integration cosets have representatives in the opposite cell for the
coarser subgroup `Q` after conjugation back by the lift. -/
def SelectedNonvanishingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (D E : Parabolic G) (w : Lift D E)
    (π : SmoothRep.{0,g,r} ℂ D.M), IsClosed (D.M : Set G) →
    ∀ [MeasurableSpace w.domain] [BorelSpace w.domain] (μ : Measure w.domain)
      [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
      (J : (D.ind π.representation).IntertwiningMap (E.ind (w.act π.representation))),
      w.Realizes π.representation μ J →
      ∀ (Q B : Subgroup G), D.N ≤ Q → IsClosed (Q : Set G) →
        IsOpenEmbedding (fun z : Q × B => (z.1 : G) * (z.2 : G)) →
        (∀ y : E.N, ∃ z : E.N, (Quotient.mk _ z : w.domain) = Quotient.mk _ y ∧
          w.rep⁻¹ * (z : G) * w.rep ∈ B) →
        ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ Q V)
          (j : (smoothInduced Q σ).IntertwiningMap (D.ind π.representation))
          (L : V →ₗ[ℂ] π), j ≠ 0 →
          (∀ f x, D.eval π.representation (j f) x = L (eval Q σ f x)) →
          ∀ c : ℂ, c ≠ 0 → ∃ f, c • J (j f) ≠ 0

end Langlands.Endoscopy.GenericIntertwining
