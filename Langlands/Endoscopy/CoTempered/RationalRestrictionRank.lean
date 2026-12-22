import Langlands.Endoscopy.CoTempered.RationalConjugateRank
import Langlands.Endoscopy.CoTempered.RationalFullOpposite
import Langlands.Representation.Aubert.General.SharpSupportRetentionReduction
import Langlands.Representation.Aubert.General.BlockAssembly

/-! # Finite length and rank on the full restriction from one support -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v

namespace Langlands

private theorem finiteJoint {H : Type u} [Group H] [TopologicalSpace H]
    {A : SmoothRep.{0,u,v} ℂ H} {T : Bool → SmoothRep.{0,u,v} ℂ H}
    (p : ∀ j, A ⟶ T j) (hp : ∀ x : A, (∀ j, SmoothRep.hom (p j) x = 0) → x = 0)
    (ht : ∀ j, (T j).HasFiniteLength) : A.HasFiniteLength := by
  let f : A ⟶ SmoothRep.finiteProductObject T := SmoothRep.ofHom {
    toLinearMap := LinearMap.pi fun j => (SmoothRep.hom (p j)).toLinearMap
    isIntertwining' h := by
      apply LinearMap.ext
      intro x
      funext j
      exact LinearMap.congr_fun ((SmoothRep.hom (p j)).isIntertwining' h) x }
  refine IsFiniteLength.of_injective (SmoothRep.finiteProductObject_hasFiniteLength ht)
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom f)) ?_
  change Function.Injective (SmoothRep.hom f)
  intro x y e
  apply sub_eq_zero.mp
  apply hp
  intro j
  rw [map_sub, sub_eq_zero]
  exact congrFun e j

namespace Aubert.Twisted.IndexTwo.SupportModel

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {D : IndexTwo H} {ι : Type u} [LinearOrder ι] (C : D.TerminalData ι)
    {A : SmoothRep.{0,u,max (u+1) v} ℂ G} {B : SmoothRep.{0,u,max (u+1) v} ℂ H}
    (S : D.SupportModel A.representation B.representation)

def factors (B : SmoothRep.{0,u,max (u+1) v} ℂ H) : Bool → SmoothRep.{0,u,max (u+1) v} ℂ H
  | false => B
  | true => SmoothRep.pullback C.action.θ B

/-- Project onto the first support and project after applying the outside element. -/
def coordinates : ∀ j, SmoothRep.restrictSubgroup H A ⟶ factors C B j
  | false => S.projection
  | true => C.toConjugate.{u,u,max (u+1) v} A ≫
      (SmoothRep.pullbackFunctor C.action.θ).map S.projection

theorem joint (x : SmoothRep.restrictSubgroup H A)
    (h : ∀ j, SmoothRep.hom (S.coordinates C j) x = 0) : x = 0 := by
  have a : S.res x = 0 := h false
  have b : S.res (A.representation D.ε x) = 0 := h true
  change (x : A) = 0
  rw [← S.proj.total x, ← S.composite, ← S.composite, a, b, map_zero, map_zero, add_zero]
  rfl

include S in
theorem restriction_finite (hB : B.HasFiniteLength) (C : D.TerminalData ι) :
    (SmoothRep.restrictSubgroup H A).HasFiniteLength := by
  apply finiteJoint (S.coordinates C) (S.joint C)
  intro j
  cases j
  · exact hB
  · exact SmoothRep.pullbackFunctor_preservesFiniteLength C.action.θ _ hB

end Aubert.Twisted.IndexTwo.SupportModel

namespace Endoscopy.CoTempered.RationalRealization
open Aubert.Twisted Aubert.Twisted.IndexTwo Aubert.General
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

section
variable {H : Subgroup G} (E : RationalRealization F H)

/-- Finite length and the fixed-rank condition on the entire restriction. -/
def restrictionRank (t : ℕ) : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ G) :=
  fun A => (SmoothRep.restrictSubgroup H A).HasFiniteLength ∧
    E.rankProperty.{u,v} t (SmoothRep.restrictSubgroup H A)

variable {E} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {D : IndexTwo H} {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    {t : ℕ} {A : SmoothRep.{0,u,max (u+1) v} ℂ G} {B : SmoothRep.{0,u,max (u+1) v} ℂ H}

include m in
theorem Matches.restrictionRank_of_pair
    (S : D.SupportModel A.representation B.representation)
    (hB : B.HasFiniteLength) (rB : E.rankProperty.{u,v} t B) : E.restrictionRank.{u,v} t A := by
  refine ⟨S.restriction_finite hB C, ?_⟩
  intro π hπ h
  have hπ' := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff E.equiv.symm π).mpr hπ
  obtain ⟨j,hj⟩ := SmoothRep.exists_isSubquotient_of_jointlyInjective
    (S.coordinates C) (S.joint C) hπ' ((SmoothRep.subquotient_pullback_right_iff E.equiv).mp h)
  have r : E.rankProperty.{u,v} t (SupportModel.factors C B j) := by
    cases j
    · exact rB
    · exact m.conjugate_rank rB
  exact r π hπ ((SmoothRep.subquotient_pullback_right_iff E.equiv).mpr hj)

end

namespace OppositeChart
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] {M : Subgroup G}
    {D : IndexTwo K.toSubgroup} {E : RationalRealization F K.toSubgroup}
    {R Q : IndexTwo.Parabolic K M} (P : E.OppositeChart R Q)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family) {t : ℕ}
    {A : SmoothRep.{0,u,max (u+1) v} ℂ M}

include m in
theorem inside_restrictionRank (hM : M ≤ K.toSubgroup) (r : P.insideRank.{u,v} t hM A) :
    E.restrictionRank.{u,v} t (R.ind A) :=
  m.restrictionRank_of_pair (A := R.ind A) (B := R.indFirst hM A) (R.inducedInside D hM A)
    (P.data.induction_preservesFiniteLength.{u,v} _
      (SmoothRep.pullbackFunctor_preservesFiniteLength (subgroupOfContinuousEquiv hM) A r.1)) r.2

include m in
theorem pair_restrictionRank (hε : D.ε ∈ M)
    {B : SmoothRep.{0,u,max (u+1) v} ℂ (K.toSubgroup.subgroupOf M)}
    (S : (D.levi M hε).SupportModel A.representation B.representation)
    {l : ℕ} (r : P.pairRank.{u,v} t l B) : E.restrictionRank.{u,v} t (R.ind A) :=
  m.restrictionRank_of_pair (A := R.ind A) (B := R.ind₀ B)
    (R.inducedPair D hε (A := A) (B := B) S)
    (P.data.induction_preservesFiniteLength.{u,v} _
      (SmoothRep.pullbackFunctor_preservesFiniteLength (leviIntersection K.toSubgroup M) B r.1.1))
    r.1.2

end OppositeChart
end Endoscopy.CoTempered.RationalRealization
end Langlands
