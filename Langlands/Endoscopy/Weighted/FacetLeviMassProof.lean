import Langlands.Endoscopy.Weighted.FacetFixerSubdivision
import Langlands.Endoscopy.Weighted.FacetFrobeniusDescentProof
import Langlands.Endoscopy.Weighted.FacetLeviFixesProof
import Langlands.Endoscopy.Weighted.FacetNonTameSupportProof
import Langlands.Endoscopy.Weighted.FacetOriginDescent
import Langlands.Endoscopy.Weighted.FacetOriginEquivariantProof
import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginInertiaFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetOriginParametersProof
import Langlands.Endoscopy.Weighted.FacetPairedReduction
import Langlands.Endoscopy.Weighted.FacetShiftProof
import Langlands.Endoscopy.Weighted.FacetStandardGeometricGradingProof
import Langlands.Endoscopy.Weighted.FacetWildComparison

/-! # Equality of Levi masses at a common position -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

private theorem ontoAtOrigin : OriginSurjectiveStatement.{i,x,y,r,u} :=
  originSurjective_of_parameters OriginFibre.tameParametersStatement

private theorem reduction : GeometricReductionStatement.{i,x,y,r,u} :=
  geometricReduction_of_fixer (geometricFixerReduction_of_point
    (geometricPointReduction_of_origin originModelExistence shiftExistence originFixerIntegral
      originInertiaFixed originFrobeniusFixed originEquivariant originKernelOpen ontoAtOrigin))

private theorem matching : CommonImageStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv f b g hg
  by_cases ht : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den
  · obtain ⟨Γ, hΓ⟩ := standardGeometricGrading hp hr hC htC hv ht
    obtain ⟨M, L, hL⟩ := geometricDescent hp hr hC htC hv ht Γ
    obtain ⟨U⟩ := reduction hp hr hC htC hv ht f Γ hΓ L hL
    obtain ⟨V⟩ := reduction hp hr hE htE hv ht b Γ hΓ L hL
    exact Chart.Coordinates.exists_matches_of_reductions htC htE hv U V hg
  · push Not at ht
    exact nonTameImage_of_support nonTameSupport nonTameSupport ontoAtOrigin ontoAtOrigin
      hp hr hC hE htC htE hv ht f b g hg

/-- The two normalized Levi masses agree at every common position. -/
theorem leviMassStatement : LeviMassStatement.{i,x,y,r,u,u',w} :=
  leviMass_of_commonReduction
    (commonReduction_of_pieces fixedGrade fixedGrade liftGradeStatement liftGradeStatement
      fullFixerTopology kernelOpen kernelOpen matching matching)
    leviFixes leviFixes

end Langlands.Endoscopy.Weighted.Facet
