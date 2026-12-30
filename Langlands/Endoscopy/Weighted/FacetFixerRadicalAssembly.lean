import Langlands.Endoscopy.Weighted.FacetFixerRadical
import Langlands.Endoscopy.Weighted.FacetRadicalTestReduction
import Langlands.Endoscopy.Weighted.FacetFixerJacobian
import Langlands.Endoscopy.Weighted.FacetFixerRadicalMass
import Langlands.Endoscopy.Weighted.FacetRegularRadical
import Langlands.Endoscopy.Weighted.UnipotentRationalDisplacement

/-! # The one-chart radical statement from its Jacobian identity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie ENNReal

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Positivity of the fixer mass and bijectivity of the displacement hold for every chart,
so the one-chart radical statement follows from its Jacobian identity. -/
theorem fixerRadical_of_fixerJacobian (h : FixerJacobianStatement.{i,x,y,r,u}) :
    FixerRadicalStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P W t v N hN hrank hv C f hC hW ν _ w hw L _ l hl U _ _ u hu
    du _
  refine ⟨measureReal_fixer_unipotent_pos hN hrank hv C hC hW ν u hu du,
    fun h1 dN _ hdN z hz m => ?_⟩
  obtain ⟨hc, hb⟩ := RationalDisplacement.continuous_bijOn_displacement_of_isRepresentedBy ν l
    hl u hu (m⁻¹ • z) (Chart.radical_injective_of_regularIn hN hrank C ν l hl z hz m)
  exact ⟨hc, hb, h hN hrank hv C f hC hW ν w hw l hl u hu du h1 dN hdN z hz m⟩

/-- The radical measure statement for a pair of charts follows from the Jacobian identity
in each of the two universes. -/
theorem radicalMeasure_of_fixerJacobian (h : FixerJacobianStatement.{i,x,y,r,u})
    (h' : FixerJacobianStatement.{i,x,y,r,u'}) : RadicalMeasureStatement.{i,x,y,r,u,u',w} :=
  radicalMeasure_of_fixerRadical (fixerRadical_of_fixerJacobian h)
    (fixerRadical_of_fixerJacobian h')

end Langlands.Endoscopy.Weighted.Facet
