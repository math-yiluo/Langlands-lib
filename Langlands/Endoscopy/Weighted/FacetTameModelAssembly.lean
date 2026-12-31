import Langlands.Endoscopy.Weighted.FacetTameModel
import Langlands.Endoscopy.Weighted.FacetModelTame
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.BruhatTits.RationalPoints.AdjointEntryBoundedness
import Langlands.Endoscopy.Weighted.FacetTameDescentModel
import Langlands.Endoscopy.Weighted.FacetNilpotentLeading
import Langlands.Endoscopy.Weighted.FacetResidualLeadingInstabilityProof
import Langlands.Endoscopy.Weighted.FiniteFieldNilpotentDescentProof
import Langlands.Endoscopy.Weighted.FacetFrobeniusDescentProof
import Langlands.Endoscopy.Weighted.FacetStandardGeometricGradingProof
import Langlands.Endoscopy.Weighted.FacetGeometricReductionProof
import Langlands.Endoscopy.Weighted.FacetGeometricSplit
import Langlands.Endoscopy.Weighted.FacetGeometricInvariantTorusProof
import Langlands.Endoscopy.Weighted.FacetGeometricSplitRank
import Langlands.Endoscopy.Weighted.FacetGeometricResidualSplitRankProof

/-! # Assembly of the full compact reductions at tame root values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

/-- At positions with tame root values, the full compact reductions and
their grading follow from the descent range, the topology of full fixers and
the tame reduction onto one residual group. -/
theorem tameCommonModel_of_pieces (hF : FixedGradeStatement.{i,x,y,r,u})
    (hF' : FixedGradeStatement.{i,x,y,r,u'}) (hL : LiftGradeStatement.{i,x,y,r,u})
    (hL' : LiftGradeStatement.{i,x,y,r,u'}) (hT : FixerTopologyStatement.{i,x,y,r,u})
    (hT' : FixerTopologyStatement.{i,x,y,r,u'}) (hG : TameReductionStatement.{i,x,y,r,u,u'}) :
    TameCommonModelStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv ht f b
  have rf : ∀ d, (f.leading v d).range = t.grade v d :=
    fun d => le_antisymm (hF htC f v d hv) (hL htC f v d hv)
  have rb : ∀ d, (b.leading v d).range = t.grade v d :=
    fun d => le_antisymm (hF' htE b v d hv) (hL' htE b v d hv)
  obtain ⟨oC, cC⟩ := hT hp hr hC htC hv
  obtain ⟨oE, cE⟩ := hT' hp hr hE htE hv
  obtain ⟨M, L, ⟨U⟩, ⟨V⟩, hU, hV, hs⟩ := hG hp hr hC hE htC htE hv ht f b
  exact ⟨{ M := M
           left := U.toCompact oC cC rf
           right := V.toCompact oE cE rb
           full := U.toCompact_full oC cC rf
           full' := V.toCompact_full oE cE rb
           graded := fun _ => ⟨L, U.toCompact_nilpotentSupport oC cC rf hU,
             V.toCompact_nilpotentSupport oE cE rb hV, hs⟩ }⟩

/-- The full compact reductions at tame root values follow from the tame
reduction alone. The descent range and the topology of full fixers follow
from `fixedGrade`, `liftGradeStatement` and `fixerTopology_of_adjointEntryBoundedness`
with `adjointEntryBoundedness`. -/
theorem tameCommonModel_of_tameReduction (hG : TameReductionStatement.{i,x,y,r,u,u'}) :
    TameCommonModelStatement.{i,x,y,r,u,u'} :=
  tameCommonModel_of_pieces fixedGrade fixedGrade liftGradeStatement liftGradeStatement
    (fixerTopology_of_adjointEntryBoundedness BruhatTits.RationalPoints.adjointEntryBoundedness)
    (fixerTopology_of_adjointEntryBoundedness BruhatTits.RationalPoints.adjointEntryBoundedness) hG

/-- The full compact reductions at tame root values follow from a tame
descent whose compatibilities force nilpotent leading terms on both charts. -/
theorem tameCommonModel_of_named (K : TameCompatibility.{i,x,y,r,u})
    (K' : TameCompatibility.{i,x,y,r,u'}) (hD : TameDescentStatement K K')
    (hN : TameNilpotentStatement K) (hN' : TameNilpotentStatement K') :
    TameCommonModelStatement.{i,x,y,r,u,u'} :=
  tameCommonModel_of_tameReduction (tameReduction_of_pieces K K' hD hN hN')

/-- A standard geometric grading, geometric descent, geometric reduction on
both charts and geometric splitting give the tame descent. Residual leading
instability on both charts and finite-field nilpotent descent then give the
tame reduction. -/
theorem tameCommonModel_of_geometric (hS : StandardGeometricGradingStatement.{i,x,y,r,u})
    (hD : GeometricDescentStatement.{i,x,y,r,u}) (hR : GeometricReductionStatement.{i,x,y,r,u})
    (hR' : GeometricReductionStatement.{i,x,y,r,u'}) (hSp : GeometricSplitStatement.{i,x,y,r,u})
    (hI : ResidualLeadingInstabilityStatement.{i,x,y,r,u})
    (hI' : ResidualLeadingInstabilityStatement.{i,x,y,r,u'})
    (hN : FiniteFieldNilpotentDescentStatement.{r}) :
    TameCommonModelStatement.{i,x,y,r,u,u'} :=
  tameCommonModel_of_tameReduction
    (tameReduction_of_geometric (tameDescent_of_geometric hS hD hR hR' hSp) hI hI' hN)

/-- At a fixed position with tame root values, both full fixers reduce to
the same residual group. Its grading gives nilpotent support on both charts
and satisfies the split comparison for the first chart. -/
theorem tameCommonModel : TameCommonModelStatement.{i,x,y,r,u,u'} :=
  tameCommonModel_of_geometric standardGeometricGrading.{i,x,y,r,u}
    geometricDescent.{i,x,y,r,u}
    geometricReduction.{i,x,y,r,u} geometricReduction.{i,x,y,r,u'}
    (geometricSplit_of_pieces geometricInvariantTorus
      (geometricSplitRank_of_residual geometricResidualSplitRank))
    residualLeadingInstability.{i,x,y,r,u} residualLeadingInstability.{i,x,y,r,u'}
    finiteFieldNilpotentDescent.{r}

end Langlands.Endoscopy.Weighted.Facet
