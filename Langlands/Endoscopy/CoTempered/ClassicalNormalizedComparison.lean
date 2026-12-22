import Langlands.Endoscopy.CoTempered.RationalTransportProof

/-! # Normalized comparison for a realized system of classical parabolics -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General SmoothRep
universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E]

local instance : NonarchimedeanGroup G where
  is_nonarchimedean := by
    intro U hU
    obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩

namespace ClassicalLevi.RationalData
variable {P : Subgroup G} {L : ClassicalLevi E P} {D : RationalRealization F G}
    (R : L.RationalData D)

/-- Normalized functor isomorphisms and their modulus, sign and occurrence comparisons
in the represented coordinates and in the conjugate standard coordinates. -/
structure Normalized where
  pointJacquet : jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.pointEquiv ≅
    pullbackFunctor D.equiv ⋙ R.pointJacquet
  pointInduction : normalizedInductionFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor D.equiv ≅
    pullbackFunctor R.pointEquiv ⋙ R.pointInduction
  standardJacquet : jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.standardEquiv ≅
    pullbackFunctor D.equiv ⋙ R.standardJacquet
  standardInduction : normalizedInductionFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor D.equiv ≅
    pullbackFunctor R.standardEquiv ⋙ R.standardInduction
  pointModulus : ∀ m, HaarModulus.closedRestrictCharacter _ R.pointClosed _
      R.pointDecomp.levi_le_normalizer m =
    HaarModulus.closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer (R.pointEquiv m)
  standardModulus : ∀ m, HaarModulus.closedRestrictCharacter _ (D.rationalClosed R.J) _
      (D.rationalDecomp R.J).levi_le_normalizer m =
    HaarModulus.closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer (R.standardEquiv m)
  positive : ∀ (pres : ParabolicRootPresentation R.p R.l R.a) (β : RealTorusSpace.Vstar R.A),
    β ∈ pres.restrictedRoots → 0 < ParabolicRootPresentation.cocharacterEvaluation R.c β
  occurs : ∀ (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
      (σ : SmoothRep.{0,u,v} ℂ L.H),
    (L.Occurs π ρ σ ↔ R.PointOccurs π ρ σ) ∧ (L.Occurs π ρ σ ↔ R.StandardOccurs π ρ σ)

def normalized : R.Normalized.{u,v} := by
  have h := (rationalTransport.{u,v} F G D).2 E P L R
  exact ⟨R.pointJacquetIso, R.pointInductionIso, R.standardJacquetIso, R.standardInductionIso,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end ClassicalLevi.RationalData

namespace ClassicalParabolics.RationalRealization
variable {C : ClassicalParabolics E G} (D : C.RationalRealization F)

/-- Rational series coverage and the normalized comparison at every maximal proper member. -/
structure NormalizedComparison where
  series : ∀ π : SmoothRep.{0,u,max (u+1) v} ℂ G,
    π.IsIrreducible → ∃ I, D.toRationalRealization.InSeries I π
  maximal : ∀ P (h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    (D.data P h).Normalized.{u,v}

def normalizedComparison : D.NormalizedComparison.{u,v} where
  series := (rationalTransport.{u,v} F G D.toRationalRealization).1
  maximal P h := (D.data P h).normalized

end ClassicalParabolics.RationalRealization
end Langlands.Endoscopy.CoTempered
