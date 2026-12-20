import Langlands.Endoscopy.Classification.LocalAubertRank
import Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof
import Langlands.Representation.Aubert.General.RationalSupportInduction
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof

/-! # Transfer of the connected support rank through standard parabolics -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.LocalGroup.RationalChart
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep
universe a g r
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : RationalChart k)

local notation "dec" => isSemidirectDecomposition_of_standardCocharacterStatement
  D.i D.ν standardCocharacter D.reductive D.maximal D.generic
local notation "hU" => canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic
local notation "hM" => canonicalStandardLevi_isClosed D.i D.ν
local notation "hL" => isSemidirectDecomposition_in_levi D.i D.ν standardLeviIntersection
  D.reductive D.maximal D.generic

/-- A presentation in the Levi at `K`, with cuspidal data on its standard
sub-Levi at `J`. The ambient index of that sub-Levi is `leviIndex K J`. -/
def LeviSeries (K : Finset D.Roots) (J : Finset K)
    (τ : SmoothRep.{0,a,max (a+1) r} ℂ (levi D.i D.ν K)) : Prop :=
  let I := leviIndex K J
  ∃ σ : SmoothRep.{0,a,max (a+1) r} ℂ (levi D.i D.ν I),
    σ.IsIrreducible ∧
    IsLeviCuspidal (parabolic D.i D.ν) (levi D.i D.ν) (unipotent D.i D.ν)
      hU I (hM I) (hL I) σ ∧
    IsSubquotient τ ((leviNormalizedInductionFunctor (hM K)
      (levi_le_of_subset D.i D.ν standardLeviIntersection D.reductive D.maximal D.generic
        I K (leviIndex_subset K J)) (hL K J) (hU I)).obj σ)

variable {K : Finset D.Roots} {J : Finset K}
    {τ : SmoothRep.{0,a,max (a+1) r} ℂ (levi D.i D.ν K)}

theorem LeviSeries.induced (hs : D.LeviSeries K J τ)
    {ξ : SmoothRep.{0,a,max (a+1) r} ℂ D.X} (hξ : ξ.IsIrreducible)
    (h : IsSubquotient ξ ((normalizedInductionFunctor (dec K) (hU K)).obj τ)) :
    IsInCuspidalSeries.{a,a,max (a+1) r} (parabolic D.i D.ν) (levi D.i D.ν)
      (unipotent D.i D.ν) dec hU
      (leviIndex K J) (hM _) (hL _) ξ := by
  obtain ⟨σ, hσ, hc, hτ⟩ := hs
  exact ⟨hξ, σ, hσ, hc, standardInduction_stages_subquotient_transitive_of_standardData.{a,r}
    D.i D.ν standardCocharacter D.reductive D.maximal D.generic standardLeviIntersection
    hU K J (hM K) σ τ ξ hτ h⟩

variable {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.X)
    (hc : ∀ x, x ∈ L.identity) (π : L.Irr.{g,max (a+1) r})

theorem pointSeries_induction (hs : D.LeviSeries K J τ)
    (h : IsSubquotient (SmoothRep.pullback e (L.model π))
      ((normalizedInductionFunctor (dec K) (hU K)).obj τ)) :
    D.PointSeries e (leviIndex K J) π :=
  LeviSeries.induced D hs
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr π.val.exists_eq.choose_spec.choose) h

theorem rank_induction (hs : D.LeviSeries K J τ)
    (h : IsSubquotient (SmoothRep.pullback e (L.model π))
      ((normalizedInductionFunctor (dec K) (hU K)).obj τ)) :
    (D.atGroup e hc).rank π = rationalCharacterRank (D.standardLevi (leviIndex K J)) :=
  D.atGroup_rank_of_series e hc π (D.pointSeries_induction e π hs h)

theorem rank_jacquet [Nontrivial τ] (hs : D.LeviSeries K J τ)
    (h : IsSubquotient τ ((jacquetFunctor (dec K) (hU K)).obj
      (SmoothRep.pullback e (L.model π)))) :
    (D.atGroup e hc).rank π = rationalCharacterRank (D.standardLevi (leviIndex K J)) := by
  have := nontrivial_normalizedInduction (dec K) (hU K)
    (continuous_standard_projection D.i D.ν standardCocharacter D.reductive D.maximal D.generic K) τ
  obtain ⟨ξ, hξ, hx⟩ := RenardIrreducibleExistence.exists_irreducible_subquotient
    ((normalizedInductionFunctor (dec K) (hU K)).obj τ)
  have hi := standardInduction_isSubquotient_of_standardData.{a,r}
    D.i D.ν standardCocharacter D.reductive D.maximal D.generic K (hU K) h
  obtain ⟨hN, hZ⟩ := rationalWeylComparison k D.G D.reductive D.T D.i D.maximal
  have roots := relativeRootSystem k D.G D.reductive D.T D.i D.maximal
  let I := (D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)
  have hπ := IsInCuspidalSeries.isInSupportCategory (rootAssociation_one D.i D.ν hN hZ I)
    (D.pointSeries_support e hc π)
  have hstable := rationalSupportCategoryInductionJacquet.{a,r} k D.G D.reductive D.T
    D.i D.maximal D.ν D.generic standardCocharacter standardLeviIntersection roots
    hN hZ hU hM I K _ hπ
  have hI := (hstable.of_isSubquotient hi).of_isSubquotient hx
  have hJ := IsInCuspidalSeries.isInSupportCategory
    (rootAssociation_one D.i D.ν hN hZ (leviIndex K J)) (LeviSeries.induced D hs hξ hx)
  obtain ⟨n, hn⟩ := exists_isAssociate_of_isInSupportCategory
    (rationalCuspidalSupportAssociation.{a,r} k D.G D.reductive D.T D.i D.maximal D.ν D.generic
      standardCocharacter standardLeviIntersection roots hN hZ hU hM)
    (fun _ _ _ hm ha σ hcusp => isLeviCuspidal_conjugation D.i D.ν D.reductive D.maximal
      D.generic standardCocharacter standardLeviIntersection roots hN hZ hU hM hm ha σ hcusp)
    (fun _ _ _ ha => rootAssociation_inv D.i D.ν hN hZ ha)
    (fun _ _ _ _ _ ha hb => rootAssociation_mul D.i D.ν hN hZ ha hb) hξ hI hJ
  have he := rootAssociation_card_eq D.i D.ν hN hZ hn
  rw [D.atGroup_rank, standardLevi, ← D.exponent_eq, ← D.exponent_eq]
  unfold ConnectedSystem.exponent
  rw [he]

end Langlands.Endoscopy.Classification.LocalGroup.RationalChart
