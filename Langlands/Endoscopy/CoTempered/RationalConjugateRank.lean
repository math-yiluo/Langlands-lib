import Langlands.Endoscopy.CoTempered.RationalTerminalRank
import Langlands.Representation.Aubert.Twisted.TerminalConjugation
import Langlands.Representation.Aubert.General.RationalAubertOrthogonal
import Langlands.Representation.Aubert.General.CanonicalRationalComplexTargetBridgesProof
import Langlands.Representation.Aubert.General.RationalSharpIrreducibleProof
import Langlands.Representation.Aubert.General.RationalRootAssociationCuspidalityTransport
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences

/-! # Reading the rank of a conjugate from the signed terminal complex -/

noncomputable section
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily Aubert.Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace Classification.LocalGroup.RationalChart
variable (E : RationalChart F)

/-- The terminal object at the degree indexed by the cardinality of `I`. -/
abbrev atSet (I : Finset E.Roots) := E.removed.terminal.{u,v} (Fintype.card E.Roots - I.card)

abbrev seriesAt (I : Finset E.Roots) (A : SmoothRep.{0,u,max (u+1) v} ℂ E.X) : Prop :=
  rationalAubertSeries E.reductive E.i E.ν E.maximal E.generic I A

theorem nontrivial_atSet {I : Finset E.Roots} {A : SmoothRep.{0,u,max (u+1) v} ℂ E.X}
    (h : E.seriesAt I A) : Nontrivial ((E.atSet.{u,v} I).obj A) := by
  have h' : ((E.atSet.{u,v} I).obj A).IsIrreducible :=
    canonicalRationalSharpIrreducible_of_rational.{u,v} rationalSharpIrreducible F E.G
      E.reductive E.T E.i E.maximal E.ν E.generic I A h
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ E.X) ((E.atSet.{u,v} I).obj A).representation.asModule

theorem subsingleton_atSet {I J : Finset E.Roots} {A : SmoothRep.{0,u,max (u+1) v} ℂ E.X}
    (h : E.seriesAt J A) (hlt : I.card < J.card) :
    Subsingleton ((E.atSet.{u,v} I).obj A) :=
  rationalAubertRankFunctor_vanish.{u,v} E.reductive E.i E.ν E.maximal E.generic
    hlt A (rationalAubertSeries_support E.reductive E.i E.ν E.maximal E.generic J h)

/-- Detect rank without tracking the actual cuspidal datum under conjugation. -/
theorem series_card_eq {I J : Finset E.Roots} {A B : SmoothRep.{0,u,max (u+1) v} ℂ E.X}
    (h : E.seriesAt I A) (k : E.seriesAt J B)
    (e : ∀ s, ((E.atSet.{u,v} s).obj A) ≃ₗ[ℂ] ((E.atSet.{u,v} s).obj B)) : I.card = J.card := by
  apply le_antisymm
  · by_contra! hlt
    have := E.subsingleton_atSet h hlt
    have := E.nontrivial_atSet k
    exact not_subsingleton _ (e J).surjective.subsingleton
  · by_contra! hlt
    have := E.subsingleton_atSet k hlt
    have := E.nontrivial_atSet h
    exact not_subsingleton _ (e I).injective.subsingleton

end Classification.LocalGroup.RationalChart

namespace CoTempered.RationalRealization
variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {D : IndexTwo H} {E : RationalRealization F H} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family)

/-- Outside conjugation transferred to the rational chart. -/
abbrev chartConjugate (E : RationalRealization F H) (C : D.TerminalData E.chart.Roots)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ E.chart.X) :=
  E.rep (SmoothRep.pullback C.action.θ (SmoothRep.pullback E.equiv.symm A))

/-- Compare all terminal degrees by the signed permutation in the concrete
family, using the chart comparisons on the two sides. -/
def Matches.conjugateDegree (A : SmoothRep.{0,u,max (u+1) v} ℂ E.chart.X) (k : ℕ) :
    ((E.chart.removed.terminal.{u,v} k).obj (E.chartConjugate C A)) ≃ₗ[ℂ]
      ((E.chart.removed.terminal.{u,v} k).obj A) :=
  let B := SmoothRep.pullback E.equiv.symm A
  let d := m.familyChart.terminalIso.{u,u,max (u+1) v} k
  let e := (C.conjugationIso.{u,u,max (u+1) v} k).app B
  let f := (E.chart.removed.terminal.{u,v} k).mapIso (SmoothRep.pullbackSymmIso E.equiv.symm A)
  (SmoothRep.equivOfIso (d.app (SmoothRep.pullback C.action.θ B)).symm).toLinearEquiv.trans
    ((SmoothRep.equivOfIso e).toLinearEquiv.trans
      (SmoothRep.equivOfIso (d.app B ≪≫ f)).toLinearEquiv)

include m in
/-- The cardinality is unchanged even when the association class changes. -/
theorem Matches.conjugate_card {I J : Finset E.chart.Roots}
    {A : SmoothRep.{0,u,max (u+1) v} ℂ E.chart.X}
    (h : E.chart.seriesAt I (E.chartConjugate C A)) (k : E.chart.seriesAt J A) :
    I.card = J.card :=
  E.chart.series_card_eq h k (fun s => m.conjugateDegree A (Fintype.card E.chart.Roots - s.card))

include m in
theorem Matches.conjugate_rank {A : SmoothRep.{0,u,max (u+1) v} ℂ H} {t : ℕ}
    (hr : E.rankProperty.{u,v} t A) : E.rankProperty.{u,v} t (SmoothRep.pullback C.action.θ A) := by
  intro π hπ h
  have ht : C.action.θ.symm = C.action.θ := by
    apply DFunLike.ext
    intro x
    apply C.action.θ.injective
    rw [ContinuousMulEquiv.apply_symm_apply, theta_theta D C.action C.conj]
  have hs := (SmoothRep.subquotient_pullback_right_iff C.action.θ).mp
    ((SmoothRep.subquotient_pullback_right_iff E.equiv).mp h)
  rw [ht] at hs
  have hirr : (E.chartConjugate C π).IsIrreducible :=
    (SmoothRep.isIrreducible_pullbackFunctor_obj_iff E.equiv _).mpr
      ((SmoothRep.isIrreducible_pullbackFunctor_obj_iff C.action.θ _).mpr
        ((SmoothRep.isIrreducible_pullbackFunctor_obj_iff E.equiv.symm _).mpr hπ))
  obtain ⟨I,hi,hI⟩ := hr _ hirr (hs.pullback E.equiv)
  obtain ⟨J,hJ⟩ := rationalAubertSeries_exists.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic π hπ
  exact ⟨J, (m.conjugate_card (A := π) hI hJ).symm.trans hi, hJ⟩

end CoTempered.RationalRealization
end Langlands.Endoscopy
