import Langlands.Stabilization.Local.Weighted.Expansions.ConjugateCoordinates
import Langlands.Stabilization.Local.Weighted.Expansions.PermutedCoordinates

/-! # Elliptic restriction in inducing coordinates -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open BaseChange HarmonicAnalysis MeasureTheory
open scoped Classical

universe u v w

namespace EllipticRestriction

variable {G H D : Type u} [Group G] [Group H] [CommGroup D]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
  {θ : G ≃* G}

/-- Label the summands fixed on the inducing space, using their own
argument changes and normalized operators. -/
structure InducingLabels {S : Type w} (down : S → Label.{u,v} G θ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : Module.End ℂ V) where
  L : PermutedCharts π
  factor : ∀ v, U v = L.a (L.c v)
  index : {j : L.I // L.perm j = j} → S
  fixed : ∀ j, L.FixedAction j.val j.property (down (index j)).model

/-- (7) for passing ambient data and (4),(6) for passing twisted data.
Only fixed inducing summands have to be matched. -/
def InducingComparison (A : TwistExtension θ H D) {R S : Type w}
    (up : R → Label.{u,v} H (.refl H)) (down : S → Label.{u,v} G θ) : Prop :=
  (∀ r, (up r).test.Passes →
    ∃ C : InducingLabels down ((up r).model.J.representation.comp A.i)
      (((up r).model.J.representation A.t).comp (up r).model.op.toLinearMap),
      ∀ j, Matches (up r).test (down (C.index j)).test) ∧
  ∀ s, (down s).test.Passes →
    ∃ (Y : Model.{u,v} H (.refl H)) (P : ConjugateCharts A Y (down s).model)
      (C : InducingLabels up Y.J.representation Y.op.toLinearMap),
      Nonempty P.I ∧ ∀ j, Matches (up (C.index j)).test (down s).test

end EllipticRestriction

open EllipticRestriction

/-- Fixed-index trace formulas, multiplicity (3) and the image on elliptic
spans under the inducing-space comparisons of III.2.4. -/
def EllipticInductionStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SigmaCompactSpace G] [SigmaCompactSpace H]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure],
    ∃ L : Submodule.span ℂ (ambientCharacters.{u,v} dh) →ₗ[ℂ] Distribution G,
      LinearMap.range L = twistedSpectrum.{u,v} dg θ ∧
      (∀ Y : Model.{u,v} H (.refl H),
        ∃ (m : character dh Y ∈ Submodule.span ℂ (ambientCharacters.{u,v} dh))
          (r : IsAdmissible (Y.J.representation.comp A.i)),
          L ⟨_, m⟩ = twistedDistribution dg (Y.J.representation.comp A.i) r
            ((Y.J.representation A.t).comp Y.op.toLinearMap) ∧
          (∀ {R : Type w} (up : R → Label.{u,v} H (.refl H))
            (C : InducingLabels up Y.J.representation Y.op.toLinearMap),
            character dh Y = ∑ j, character dh (up (C.index j)).model) ∧
          (∀ {S : Type w} (down : S → Label.{u,v} G θ)
            (C : InducingLabels down (Y.J.representation.comp A.i)
              ((Y.J.representation A.t).comp Y.op.toLinearMap)),
            L ⟨_, m⟩ = ∑ j, character dg (down (C.index j)).model) ∧
          ∀ (X : Model.{u,v} G θ) (P : ConjugateCharts A Y X),
            L ⟨_, m⟩ = (Fintype.card P.I : ℂ) • character dg X) ∧
      ∀ {R S : Type w} (up : R → Label.{u,v} H (.refl H)) (down : S → Label.{u,v} G θ),
        InducingComparison A up down → Submodule.map L (ambientSpan up dh) = twistedSpan down dg

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.EllipticInductionStatement
