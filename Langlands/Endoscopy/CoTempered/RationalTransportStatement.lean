import Langlands.Endoscopy.CoTempered.RationalMaximal

/-! # Rational comparison for the normalized functors and their constituents -/

noncomputable section
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General SmoothRep

universe u v

/-- Support in a rational chart, and comparison of normalized induction, restriction,
modulus, positive direction and occurrence for every realized classical Levi. -/
def RationalTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : Type u) [Group G] [TopologicalSpace G] (D : RationalRealization F G),
    (∀ π : SmoothRep.{0,u,max (u+1) v} ℂ G, π.IsIrreducible → ∃ I, D.InSeries I π) ∧
    ∀ [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      (E : Type u) [Field E] [TopologicalSpace E] [Algebra F E]
      (P : Subgroup G) (L : ClassicalLevi E P) (R : L.RationalData D),
      letI : NonarchimedeanGroup G := {
        is_nonarchimedean := by
          intro U hU
          obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
            Topology.isLocallyProfinite_of_mathlib).2 U hU
          exact ⟨K, hK⟩ }
      letI := D.chart.reductive.smooth
      Nonempty (jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.pointEquiv ≅
        pullbackFunctor D.equiv ⋙ R.pointJacquet) ∧
      Nonempty (normalizedInductionFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor D.equiv ≅
        pullbackFunctor R.pointEquiv ⋙ R.pointInduction) ∧
      Nonempty (jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.standardEquiv ≅
        pullbackFunctor D.equiv ⋙ R.standardJacquet) ∧
      Nonempty (normalizedInductionFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor D.equiv ≅
        pullbackFunctor R.standardEquiv ⋙ R.standardInduction) ∧
      (∀ m, HaarModulus.closedRestrictCharacter _ R.pointClosed _
          R.pointDecomp.levi_le_normalizer m =
        HaarModulus.closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer
          (R.pointEquiv m)) ∧
      (∀ m, HaarModulus.closedRestrictCharacter _ (D.rationalClosed R.J) _
          (D.rationalDecomp R.J).levi_le_normalizer m =
        HaarModulus.closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer
          (R.standardEquiv m)) ∧
      (∀ (pres : ParabolicRootPresentation R.p R.l R.a) (β : RealTorusSpace.Vstar R.A),
        β ∈ pres.restrictedRoots → 0 < ParabolicRootPresentation.cocharacterEvaluation R.c β) ∧
      ∀ (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
        (σ : SmoothRep.{0,u,v} ℂ L.H),
        (L.Occurs π ρ σ ↔ R.PointOccurs π ρ σ) ∧ (L.Occurs π ρ σ ↔ R.StandardOccurs π ρ σ)

end Langlands.Endoscopy.CoTempered
