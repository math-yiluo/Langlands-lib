import Langlands.Endoscopy.Classification.LocalAubertRank
import Langlands.Representation.Aubert.General.CuspidalInductionExclusion
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof
import Langlands.GroupScheme.Rational.RelativeRankProof
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof

/-! # Support of a cuspidal packet representative -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep Packet
universe u v w i g r o a
variable {k : Type a} [Field k]

namespace LocalGroup.RationalChart
variable (D : RationalChart k)

theorem centerRank_eq : D.centerRank = rationalCharacterRank D.G := by
  have ht := (relativeRank.2 k D.G D.reductive D.T D.i D.maximal).2.2.2.2.1
  have hr := (relativeRank.1 k D.G D.reductive D.T D.i D.maximal D.ν D.generic).2.2
  change relativeRootRank D.i = Nat.card D.Roots at hr
  unfold centerRank
  rw [ht, hr, Nat.card_eq_fintype_card, Nat.add_sub_cancel_left]

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.X)
    (hc : ∀ x, x ∈ L.identity) (π : L.Irr.{g,max (a+1) r})

local notation "dec" => isSemidirectDecomposition_of_standardCocharacterStatement
  D.i D.ν standardCocharacter D.reductive D.maximal D.generic
local notation "hU" => canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic

/-- Cuspidality on the rational points, tested at every proper standard parabolic. -/
def PointCuspidal (π : L.Irr.{g,max (a+1) r}) : Prop :=
  IsCuspidal (parabolic D.i D.ν) (levi D.i D.ν) (unipotent D.i D.ν) dec hU
    (SmoothRep.pullback e (L.model π))

theorem cuspidal_index {I : Finset D.Roots} {ξ : SmoothRep.{0,a,max (a+1) r} ℂ D.X}
    (hπ : IsCuspidal (parabolic D.i D.ν) (levi D.i D.ν) (unipotent D.i D.ν) dec hU ξ)
    (hs : IsInCuspidalSeries.{a,a,max (a+1) r} (parabolic D.i D.ν) (levi D.i D.ν)
      (unipotent D.i D.ν) dec hU I (canonicalStandardLevi_isClosed D.i D.ν I)
      (isSemidirectDecomposition_in_levi D.i D.ν standardLeviIntersection
        D.reductive D.maximal D.generic I) ξ) : I = Finset.univ := by
  by_contra hI
  obtain ⟨hi, σ, _, _, hσ⟩ := hs
  have := D.reductive.smooth
  have hwhole := CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{a,max (a+1) r}
    k D.G D.reductive D.T D.i D.maximal D.ν D.generic standardCocharacter
    (relativeRootSystem k D.G D.reductive D.T D.i D.maximal) hU
  have hn : Nontrivial ξ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ D.X) ξ.representation.asModule
  have hδ := standardUnipotent_isUnimodular D.i D.ν hU
    (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
      D.i D.ν standardCocharacter D.reductive D.maximal D.generic)
  exact CuspidalSupport.rationalNoCuspidalSubquotientProperty_of_properInduction_decomposition
    D.G D.i D.ν dec hU hwhole I hI (hδ I) σ _ hn hσ hπ

theorem series_eq_univ_of_cuspidal {I : Finset D.Roots}
    (hπ : D.PointCuspidal e π) (hs : D.PointSeries e I π) : I = Finset.univ :=
  D.cuspidal_index hπ hs

theorem rank_cuspidal (hπ : D.PointCuspidal e π) :
    (D.atGroup e hc).rank π = rationalCharacterRank D.G := by
  have hs := D.pointSeries_support e hc π
  rw [D.series_eq_univ_of_cuspidal e π hπ hs] at hs
  exact (D.atGroup_rank_univ e hc π hs).trans D.centerRank_eq

open MeasureTheory

theorem models_rank_cuspidal (mG : Measure D.X) [mG.IsHaarMeasure]
    (τ : (D.group mG).Irr.{a,max (a+1) r})
    (hτ : IsCuspidal (parabolic D.i D.ν) (levi D.i D.ν) (unipotent D.i D.ν) dec hU
      ((D.group mG).model τ)) :
    (D.models.{a,r} mG).rank τ = rationalCharacterRank D.G := by
  have hs : (D.system.{a,r} mG).support τ = Finset.univ :=
    D.cuspidal_index hτ
      ((D.system.{a,r} mG).series _ τ.val.exists_eq.choose_spec.choose).choose_spec
  rw [D.rank_eq, hs, ← D.exponent_eq, ← D.centerRank_eq]
  simp [ConnectedSystem.exponent]

end LocalGroup.RationalChart

namespace PacketTable.Operators
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (a+1) r,o} K} (T : B.Operators k)
    {G : B.C.G} (h : B.C.kind G ≠ .evenO) (π : B.S.Irr G)

theorem rank_cuspidal (hπ : (T.chart G h).PointCuspidal (T.equiv G h) π) :
    T.rank G π = rationalCharacterRank (T.chart G h).G := by
  unfold rank models
  rw [dite_eq_right h]
  exact (T.chart G h).rank_cuspidal _ (B.Y.connected G h) π hπ

theorem rank_cuspidal_zero (hπ : (T.chart G h).PointCuspidal (T.equiv G h) π)
    (hG : IsSemisimple (T.chart G h).G) : T.rank G π = 0 :=
  (T.rank_cuspidal h π hπ).trans hG.rationalCharacterRank_eq_zero

end PacketTable.Operators
end Langlands.Endoscopy.Classification
