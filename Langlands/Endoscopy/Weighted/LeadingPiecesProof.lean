import Langlands.Endoscopy.Weighted.LeadingPairedPositions
import Langlands.Endoscopy.Weighted.LeadingPositionsProof
import Langlands.Endoscopy.Weighted.FacetSpecial
import Langlands.Endoscopy.Weighted.FacetTameModelAssembly
import Langlands.Endoscopy.Weighted.FacetVolumeFactor
import Langlands.Endoscopy.Weighted.LeadingTestProof
import Langlands.Endoscopy.Weighted.PositionLieProof

/-! # The two leading position expansions from tame common models

`leadingPieces` applies `leadingPieces_of_tamePositions` to the common
position lists of `leadingPositionsStatement`. Admissibility gives tame root values, so
`tameCommonModel` supplies compatible reductions at each position.
`Inherited.At.volume_eq` compares the two fixer masses directly. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- The common list gives two integral identities with the same grade tests and
compact volumes, using common residual models only at tame positions. -/
theorem leadingPieces_of_tamePositions
    (hlist : LeadingPositionsStatement.{i,x,y,r,u,u'}) :
    LeadingPiecesStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he hbase hv hf Y Y' Z h o o' hpair J U U' φ hφ u w₀ H H' s g g'
    hu hw₀ hg hs L L'
  obtain ⟨m,p,p',w,τ,hp₁,hp₂,hm⟩ := hlist hp hr W t Y.words Y'.words Y.realizes Y'.realizes
    Y.sub Y.i Y'.i Y.levi Y'.levi g g' hg s L.realizes L'.realizes h.1 u hs H.j H'.j
    L.restricts L'.restricts H.H.base.special.maxApartment H'.H.base.special.maxApartment
    H.H.realizes H'.H.realizes v d Z hv rfl _ _ _ _ L.orbit L'.orbit Y.f H.H.f Y'.f H'.H.f
    J U.compact U'.compact U.full U'.full
  have hw (i : Fin m) : u.Admissible (w i) d := ⟨hs.position (hm i).1.1, (hm i).1.2⟩
  let M (i : Fin m) := (tameCommonModel hp hr H.H.words H'.H.words H.H.realizes H'.H.realizes
    (hw i).1 (hw i).tame_roots H.H.f H'.H.f).some
  let D₀ (i : Fin m) : H.H.At (M i).M := (M i).leftAt H.H
  let D₀' (i : Fin m) : H'.H.At (M i).M := (M i).rightAt H'.H
  have hl := L.sum_positions U leadingTestPullback positionLie φ hφ (o.converges U φ)
    D₀ p τ hp₁ (fun i => (hm i).2.1)
  have hr' := L'.sum_positions U' leadingTestPullback positionLie φ hφ (o'.converges U' φ)
    D₀' p' τ hp₂ (fun i => (hm i).2.2)
  refine ⟨m, w, fun i => (M i).M, D₀, D₀', p, p',
    fun i => leadingTest (τ i) (L.gradePoint (D₀ i)) φ, ?_, hl.2, hr'.2⟩
  intro i
  have hfin := finiteGrade u (w i) d
  exact ⟨(hm i).1, hw i, hfin, (hm i).2.1.carries, (hm i).2.2.carries,
    (D₀ i).volume_eq (D₀' i) hp hr hw₀.1 (hw i).1, hl.1 i, hr'.1 i⟩

/-- The two orbital integrals expand over the same admissible positions
with common grade tests and equal fixer masses. -/
theorem leadingPieces : LeadingPiecesStatement.{i,x,y,r,u,u',w} :=
  leadingPieces_of_tamePositions leadingPositionsStatement

end Langlands.Endoscopy.Weighted.Facet
