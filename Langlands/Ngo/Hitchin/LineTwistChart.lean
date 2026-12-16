import Langlands.Ngo.Hitchin.LineTwist
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeBaseChange

/-! # Scheme charts of the scalar twist

An arbitrary trivialization gives a local representation and, for a
represented twist, an actual isomorphism after base change.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C Z : Over Y} {D : LineBundle Y}

/-- A scheme over `Z` regarded as a test over `Y` maps canonically to `Z`. -/
def testProjection (Z : Over Y) (W : Over Z.left) : (Over.map Z.hom).obj W ⟶ Z :=
  Over.homMk W.hom rfl

theorem testProjection_natural (Z : Over Y) {W W' : Over Z.left} (f : W' ⟶ W) :
    (Over.map Z.hom).map f ≫ testProjection Z W = testProjection Z W' := by
  ext1
  exact Over.w f

variable (δ : Dilation C) (e : LineFrame D Z)

/-- A frame on the base of a slice identifies the restricted twist with the
original functor of points there. -/
def twistTrivialization :
    (Over.map Z.hom).op ⋙ lineTwistFunctor δ D ≅
      (Over.map Z.hom).op ⋙ (schemeYoneda Y).obj C :=
  NatIso.ofComponents (fun W =>
    ((TwistedPoint.frameEquiv δ (e.restrict (testProjection Z W.unop))).trans
      Equiv.ulift.symm).toIso) (by
    intro W W' f
    apply ConcreteCategory.hom_ext
    intro x
    let g := (Over.map Z.hom).map f.unop
    let t := e.restrict (testProjection Z W.unop)
    change ULift.up (x.coord (𝟙 _ ≫ g) (e.restrict (testProjection Z W'.unop))) =
      ULift.up (g ≫ x.coord (𝟙 _) t)
    have eq : t.restrict g = e.restrict (testProjection Z W'.unop) := by
      unfold t g
      rw [LineFrame.restrict_comp, testProjection_natural]
    rw [x.naturality, eq, Category.id_comp, Category.comp_id])

/-- The pulled-back coefficient scheme represents the twist over a framed test. -/
def lineTwistLocalRepresentation :
    (schemeYoneda Z.left).obj ((Over.pullback Z.hom).obj C) ≅
      (Over.map Z.hom).op ⋙ lineTwistFunctor δ D :=
  schemeYonedaBaseChangeIso Z.hom C ≪≫ (twistTrivialization δ e).symm

namespace LineTwist

variable {δ} (T : LineTwist δ D)

/-- Scheme-level coordinates, for example over a formal disc. -/
def chartIso : (Over.pullback Z.hom).obj T.bundle ≅ (Over.pullback Z.hom).obj C :=
  (schemeYoneda Z.left).preimageIso
    (representedBaseChangeIso Z.hom T.bundle T.represents ≪≫
      (lineTwistLocalRepresentation δ e).symm)

/-- The scheme chart acts by the specified coordinate equivalence. -/
theorem chartIso_apply {W : Over Z.left} (x : W ⟶ (Over.pullback Z.hom).obj T.bundle) :
    x ≫ (T.chartIso e).hom = (Over.mapPullbackAdj Z.hom).homEquiv W C
      (T.chart (e.restrict (testProjection Z W))
        (((Over.mapPullbackAdj Z.hom).homEquiv W T.bundle).symm x)) := by
  have h : (schemeYoneda Z.left).map (T.chartIso e).hom =
      (representedBaseChangeIso Z.hom T.bundle T.represents ≪≫
        (lineTwistLocalRepresentation δ e).symm).hom := by simp [chartIso]
  exact congrArg ULift.down (types_congr_hom (NatTrans.congr_app h (op W)) (ULift.up x))

end LineTwist

/-- In a frame the twisted map is the base change of the untwisted one. -/
theorem Dilation.Equivariant.map_chartIso {δ : Dilation C} {C' : Over Y} {δ' : Dilation C'}
    {φ : C ⟶ C'} (h : δ.Equivariant δ' φ) (T : LineTwist δ D) (T' : LineTwist δ' D) :
    (Over.pullback Z.hom).map (h.map T T') ≫ (T'.chartIso e).hom =
      (T.chartIso e).hom ≫ (Over.pullback Z.hom).map φ := by
  have eq := T.chartIso_apply e (𝟙 _)
  rw [Category.id_comp] at eq
  rw [T'.chartIso_apply, eq, ← Adjunction.homEquiv_naturality_right,
    ← h.map_chart, ← Adjunction.homEquiv_naturality_right_symm, Category.id_comp]

end Langlands.Ngo.Hitchin
