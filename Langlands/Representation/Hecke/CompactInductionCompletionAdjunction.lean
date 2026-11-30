import Langlands.Representation.Hecke.CompactInductionHeckeProof
import Langlands.Representation.Hecke.HomomorphismProof
import Langlands.Representation.Hecke.PseudoRestrictionCompactCompletion

/-! # Relative compact induction and the restricted compact-open completion -/

set_option autoImplicit false

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.Hecke.Homomorphism

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
  [NonarchimedeanGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μG : Measure G) [μG.IsHaarMeasure]
  (H : Subgroup G) [LocallyCompactSpace H] (hH : IsClosed (H : Set G))
  (μH : Measure H) [μH.IsHaarMeasure]

/-- Compact induction with the relative modular twist is left adjoint to
the subgroup-smooth part of the compact-open completion. -/
def compactModularInductionCompletionAdjunction :
    (SmoothRep.toRep ⋙ Induction.normalizedCompactInductionFunctor.{0, u, max u v} H
      (relativeModularCharacter H.subtype continuous_subtype_val)) ⊣
      smoothCompletionPullbackFunctor.{u, u, max u v} H.subtype := by
  let h := smoothInductionAdjunctionStatement.{u, u, v}
    G H μG μH H.subtype continuous_subtype_val
  let eG := h.choose
  let eH := h.choose_spec.choose
  letI := eG
  let compactInduction : SmoothRep.{0, u, max u v} ℂ H ⥤ SmoothRep.{0, u, max u v} ℂ G :=
      SmoothRep.toRep ⋙ Induction.normalizedCompactInductionFunctor.{0, u, max u v} H
        (relativeModularCharacter H.subtype continuous_subtype_val)
  let leftIso : smoothP μG μH H.subtype continuous_subtype_val eG ≅ compactInduction :=
    Iso.compInverseIso
      (F := tensorInductionHeckeFunctor.{u, max u v} μG H μH) (G := compactInduction)
      (H := (heckeNondegenerateModuleFunctor.{u, max u v} μG).asEquivalence)
      (compactComparisonNatIso.{u, max u v} μG H hH μH)
  let adj := h.choose_spec.choose_spec.2.2.some
  exact (adj.ofNatIsoLeft leftIso).ofNatIsoRight
    (smoothPseudoRestrictionCompactCompletionIso μG μH H.subtype continuous_subtype_val eH)

end Langlands.Hecke.Homomorphism
