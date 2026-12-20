import Langlands.Endoscopy.CoTempered.RationalTransportStatement
import Langlands.Representation.Aubert.General.RationalCuspidalSeriesExistenceProof

/-! # Support and occurrence in rational coordinates -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep WeylBranchPieces

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

/-- The standard cuspidal support theorem in a chart needs only irreducibility. -/
theorem RationalRealization.exists_inSeries (D : RationalRealization F G)
    (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (hπ : π.IsIrreducible) : ∃ I, D.InSeries I π :=
  rationalCuspidalSeriesExistence.{u,v} F D.chart.G D.chart.reductive D.chart.T D.chart.i
    D.chart.maximal D.chart.ν D.chart.generic standardCocharacter standardLeviIntersection
    (relativeRootSystem F D.chart.G D.chart.reductive D.chart.T D.chart.i D.chart.maximal)
    D.rationalClosed (canonicalStandardLevi_isClosed D.chart.i D.chart.ν) (D.rep π)
    ((isIrreducible_comp_continuousMulEquiv_iff π.representation D.equiv).mpr hπ)

private theorem constituent_iff {H : Type u} [Group H] [TopologicalSpace H]
    {W : Type v} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G W)
    (e : H ≃ₜ* G) (A : SmoothRep.{0,u,v} ℂ G) (B : SmoothRep.{0,u,v} ℂ H)
    (i : pullback e A ≅ B) :
    (τ.IsIrreducible ∧ IsSubquotient A.representation τ) ↔
      (Representation.IsIrreducible (τ.comp e.toMonoidHom) ∧
        IsSubquotient B.representation (τ.comp e.toMonoidHom)) := by
  refine and_congr (isIrreducible_comp_continuousMulEquiv_iff τ e).symm ⟨?_, ?_⟩
  · exact fun h => IsSubquotient.of_equiv_left (equivOfIso i).symm (h.comp e.toMonoidHom)
  · intro h
    have h' := IsSubquotient.of_equiv_left (equivOfIso i) h
    have ht : (τ.comp e.toMonoidHom).comp e.symm.toMonoidHom = τ := by
      ext g w
      change τ (e (e.symm g)) w = τ g w
      rw [e.apply_symm_apply]
    rw [← ht]
    exact IsSubquotient.of_comp_symm e.symm.toMulEquiv h'

section Occurrence
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E] {P : Subgroup G}
    {L : ClassicalLevi E P} {D : RationalRealization F G} (R : L.RationalData D)
    (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,v} ℂ L.H)

local instance : NonarchimedeanGroup G where
  is_nonarchimedean := by
    intro U hU
    obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩

theorem ClassicalLevi.RationalData.occurs_point_iff :
    L.Occurs π ρ σ ↔ R.PointOccurs π ρ σ :=
  constituent_iff (L.tensorAction ρ σ) R.pointEquiv ((jacquetFunctor L.decomp L.closed).obj π)
    (R.pointJacquet.obj (D.rep π)) (R.pointJacquetIso.app π)

theorem ClassicalLevi.RationalData.occurs_standard_iff :
    L.Occurs π ρ σ ↔ R.StandardOccurs π ρ σ :=
  constituent_iff (L.tensorAction ρ σ) R.standardEquiv ((jacquetFunctor L.decomp L.closed).obj π)
    (R.standardJacquet.obj (D.rep π)) (R.standardJacquetIso.app π)

theorem rationalTransport : RationalTransportStatement.{u,v} := by
  intro F _ _ _ _ G _ _ D
  refine ⟨D.exists_inSeries, ?_⟩
  intro _ _ _ _ E _ _ _ P L R
  let := D.chart.reductive.smooth
  refine ⟨⟨R.pointJacquetIso⟩, ⟨R.pointInductionIso⟩, ⟨R.standardJacquetIso⟩,
    ⟨R.standardInductionIso⟩, ?_, ?_, ?_, fun π ρ σ =>
      ⟨R.occurs_point_iff π ρ σ, R.occurs_standard_iff π ρ σ⟩⟩
  · exact GroupTransport.closedRestrictCharacter_transport D.equiv R.pointU R.pointM
      L.closed R.pointClosed L.decomp.levi_le_normalizer R.pointDecomp.levi_le_normalizer
  · exact GroupTransport.closedRestrictCharacter_transport (D.conjugated R.x) R.standardU
      R.standardM L.closed (D.rationalClosed R.J) L.decomp.levi_le_normalizer
      (D.rationalDecomp R.J).levi_le_normalizer
  · intro pres β hβ
    exact pres.cocharacterEvaluation_pos_of_mem_restrictedRoots R.hr R.c R.orientation hβ

end Occurrence
end Langlands.Endoscopy.CoTempered
