import Langlands.Endoscopy.CoTempered.RationalAubertAction
import Langlands.Representation.Aubert.General.RationalAubertExactProof
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Exactness and faithfulness in a rational chart -/

noncomputable section
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Aubert.General.RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
  (D : RationalRealization F G)

private theorem pullback_exact {H : Type u} [Group H] [TopologicalSpace H] (e : H ≃ₜ* G)
    (T : SmoothRep.{0,u,v} ℂ H ⥤ SmoothRep.{0,u,v} ℂ H)
    (hl : SmoothRep.PreservesFiniteLength T) (he : SmoothRep.PreservesFiniteLengthShortExact T) :
    SmoothRep.PreservesFiniteLengthShortExact
      (SmoothRep.pullbackFunctor e ⋙ T ⋙ SmoothRep.pullbackFunctor e.symm) :=
  SmoothRep.PreservesFiniteLengthShortExact.comp
    (SmoothRep.pullbackFunctor_preservesFiniteLength e)
    (SmoothRep.pullbackFunctor_preservesShortExact e)
    (SmoothRep.PreservesFiniteLengthShortExact.comp hl he
      (SmoothRep.pullbackFunctor_preservesShortExact e.symm))

private theorem pullback_irreducible {H : Type u} [Group H] [TopologicalSpace H] (e : H ≃ₜ* G)
    (T : SmoothRep.{0,u,v} ℂ H ⥤ SmoothRep.{0,u,v} ℂ H)
    (hi : ∀ X, X.IsIrreducible → (T.obj X).IsIrreducible) (X : SmoothRep.{0,u,v} ℂ G)
    (h : X.IsIrreducible) :
    ((SmoothRep.pullbackFunctor e ⋙ T ⋙ SmoothRep.pullbackFunctor e.symm).obj X).IsIrreducible :=
  (isIrreducible_comp_continuousMulEquiv_iff
    (T.obj ((SmoothRep.pullbackFunctor e).obj X)).representation e.symm).mpr
    (hi _ ((isIrreducible_comp_continuousMulEquiv_iff X.representation e).mpr h))

theorem aubertFunctor_preservesShortExact :
    SmoothRep.PreservesFiniteLengthShortExact D.aubertFunctor.{u,v} :=
  pullback_exact D.equiv D.chart.aubertFunctor.{u,v}
    (rationalAubertFunctor_preservesFiniteLength.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic)
    (rationalAubertFunctor_preservesShortExact.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic)

theorem aubertFunctor_irreducible (X : SmoothRep.{0,u,max (u+1) v} ℂ G)
    (h : X.IsIrreducible) : (D.aubertFunctor.{u,v}.obj X).IsIrreducible :=
  pullback_irreducible D.equiv D.chart.aubertFunctor.{u,v}
    (rationalAubertFunctor_irreducible.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic) X h

/-- Exactness on the concrete finite-length category. -/
theorem aubertAction_exact : SmoothRep.ExactOnFiniteLength D.aubertAction.{u,v} := by
  unfold aubertAction
  exact SmoothRep.finiteLengthAction_exact (F := D.aubertFunctor.{u,v})
    D.aubertFunctor_preservesFiniteLength.{u,v} D.aubertFunctor_preservesShortExact.{u,v}

instance aubertAction_faithful : D.aubertAction.{u,v}.Faithful :=
  SmoothRep.PreservesFiniteLengthShortExact.faithful (F := D.aubertFunctor.{u,v})
    D.aubertFunctor_preservesShortExact.{u,v} D.aubertFunctor_preservesFiniteLength.{u,v}
    D.aubertFunctor_irreducible.{u,v}

end Langlands.Endoscopy.CoTempered.RationalRealization
