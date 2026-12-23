import Langlands.Endoscopy.Weighted.LeadingConvergence
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof

/-! # Simultaneous evaluation of the two leading position sums -/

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

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}

/-- Use the full fixer on the first side of a common residual model. -/
def CommonModel.leftAt (Y : Inherited t S W v₀ e P) {C' : Chart R P'} {f' : C'.Coordinates}
    (M : CommonModel Y.f f' t v) : Y.At M.M := ⟨M.left, M.full⟩

/-- Use the full fixer on the second side of a common residual model. -/
def CommonModel.rightAt (Y' : Inherited t S W v₀ e P') {C : Chart R P} {f : C.Coordinates}
    (M : CommonModel f Y'.f t v) : Y'.At M.M := ⟨M.right, M.full'⟩

private theorem apartment_of_base {C : Chart R P} (b : C.Base v₀) : C.MaxApartment := by
  obtain ⟨T,ha,a,hm,hc,_⟩ := b.special
  exact ⟨T,ha,a,hm,hc⟩

/-- The common list gives two integral identities with the same grade tests and
compact volumes. The orbit integrals themselves are evaluated separately. -/
theorem leadingPieces_of_positions
    (hlist : LeadingPositionsStatement.{i,x,y,r,u,u'})
    (hmodel : CommonModelStatement.{i,x,y,r,u,u'})
    (hlaw : HeightLawStatement.{i,x,y,r,u,u',w})
    (htest : LeadingTestStatement.{i,x,y,r,u})
    (htest' : LeadingTestStatement.{i,x,y,r,u'})
    (hpos : PositionLieStatement.{u,u,u,u,u,0,w,0})
    (hpos' : PositionLieStatement.{u',u',u',u',u',0,w,0}) :
    LeadingPiecesStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he hbase hv hf Y Y' Z h o o' hpair J U U' φ hφ u w₀ H H' s g g'
    hu hw₀ hg hs L L'
  obtain ⟨m,p,p',w,τ,hp₁,hp₂,hm⟩ := hlist hp hr W t Y.words Y'.words Y.realizes Y'.realizes
    Y.sub Y.i Y'.i Y.levi Y'.levi g g' hg s L.realizes L'.realizes h.1 u hs H.j H'.j
    L.restricts L'.restricts (apartment_of_base H.H.base) (apartment_of_base H'.H.base)
    H.H.realizes H'.H.realizes v d Z hv rfl _ _ _ _ L.orbit L'.orbit Y.f H.H.f Y'.f H'.H.f
    J U.compact U'.compact U.full U'.full
  have hw (i : Fin m) : u.Admissible (w i) d := ⟨hs.position (hm i).1.1, (hm i).1.2⟩
  let M (i : Fin m) := (hmodel hp hr H.H.words H'.H.words H.H.realizes H'.H.realizes
    (hw i).1 H.H.f H'.H.f).some
  let D₀ (i : Fin m) : H.H.At (M i).M := (M i).leftAt H.H
  let D₀' (i : Fin m) : H'.H.At (M i).M := (M i).rightAt H'.H
  have hl := L.sum_positions U htest hpos φ hφ (o.converges U φ) D₀ p τ hp₁ (fun i => (hm i).2.1)
  have hr' := L'.sum_positions U' htest' hpos' φ hφ (o'.converges U' φ) D₀' p' τ hp₂
    (fun i => (hm i).2.2)
  refine ⟨m, w, fun i => (M i).M, D₀, D₀', p, p',
    fun i => leadingTest (τ i) (L.gradePoint (D₀ i)) φ, ?_, hl.2, hr'.2⟩
  intro i
  have hfin := finiteGrade u (w i) d
  exact ⟨(hm i).1, hw i, hfin, (hm i).2.1.carries, (hm i).2.2.carries,
    (hlaw (T := ∅) (q := ∅) hp hr hu hw₀.1 (hw i).1 hfin (D₀ i) (D₀' i)).1, hl.1 i, hr'.1 i⟩

end Langlands.Endoscopy.Weighted.Facet
