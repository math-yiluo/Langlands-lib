import Langlands.Endoscopy.Weighted.DiagramBarredTori
import Langlands.Endoscopy.Weighted.PinnedDiagramRoots
import Langlands.Ngo.Local.PinnedCentrePoints

/-! # Matching from the original pinning and the three geometric covers -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard DiagramOriginalDirection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
attribute [local instance] twistedLeviTopology

universe a b d e v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {T : TwistedLeviModel A U m}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- A geometric pinning with the prescribed torus, parabolic and based
twist on the original group. -/
structure DiagramOriginalPinning (T : TwistedLeviModel A U m) where
  pin : SplitPinning (baseChanged F Ω G)
  chart : (𝕋).obj D.T ≅ pin.torus
  torus : CommGroupScheme.groupHom chart.hom ≫ pin.inclusion = (𝔹).map D.t ≫ (𝔹).map m
  contained : Dynamic.parabolic pin.positiveGm ≤
    (SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫
      T.ambient.genericIso.hom)).baseChange (algebraBaseMap F Ω)
  θ : pin.rootDatum.Aut
  based : θ.indexEquiv '' pin.base.support = pin.base.support
  action : ∀ x, θ.coweightEquiv.symm x ≫ chart.inv =
    diagramPush ((𝔹).map D.α.asIso.hom) (x ≫ chart.inv)

namespace DiagramOriginalPinning
attribute [local instance] affineEndo finiteEndo
variable {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B}
  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} (E : DiagramOriginalPinning T)
  (Q : DiagramUnramified O ε) (s : (firstPin Q).rootDatum.Base)

def datum : BasedDatum.{0,0,0} := Ngo.Local.datumOfPinning E.pin

def coord : E.datum.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T) :=
  LinearEquiv.ofBijective (RealTorusSpace.cocharacterMapInt E.chart.inv) (by
    refine Function.bijective_iff_has_inverse.mpr ⟨RealTorusSpace.cocharacterMapInt E.chart.hom,
      fun y => ?_, fun y => ?_⟩
    · change (y ≫ E.chart.inv) ≫ E.chart.hom = y
      rw [Category.assoc, E.chart.inv_hom_id, Category.comp_id]
    · change (y ≫ E.chart.hom) ≫ E.chart.inv = y
      rw [Category.assoc, E.chart.hom_inv_id, Category.comp_id])

theorem coord_chart (y : E.datum.Y) : y = E.coord y ≫ E.chart.hom := by
  change y = (y ≫ E.chart.inv) ≫ E.chart.hom
  rw [Category.assoc, E.chart.inv_hom_id, Category.comp_id]

theorem coord_action (x : E.datum.Y) : E.coord (diagramTwist (D := E.datum) E.θ x) =
    diagramPush ((𝔹).map D.α.asIso.hom) (E.coord x) := E.action x

def refCoords : DiagramReferenceCoordinates D E.datum (sourcePinned Q s).datum :=
  actualReference (R := E.datum) Q s E.coord E.θ E.coord_action

theorem endoscopic (y : (sourcePinned Q s).datum.Y) : (E.refCoords Q s).endoscopic Q y = y :=
  actualReference_endoscopic (R := E.datum) Q s E.coord E.θ E.coord_action y

def borel : DiagramOriginalBorel T (E.refCoords Q s) where
  pin := E.pin
  chart := E.chart
  torus := E.torus
  index := Equiv.refl _
  based _ := Iff.rfl
  roots i y := by
    change E.pin.rootDatum.toLinearMap (E.pin.rootDatum.root i) y =
      latticePairing E.pin.torus (E.pin.rootDatum.root i) (E.coord y ≫ E.chart.hom)
    rw [E.pin.isRootDatum.1, ← E.coord_chart]
  contained := E.contained

end DiagramOriginalPinning

namespace Unramified.PinnedLevi.GeometricTarget
open CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology Langlands.Geometry.Building TwistedConjugacy
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] diagramTopology affineGroup PinnedField.topology
  affineSource affineTarget DiagramUnramifiedCharts.affineEndo affineFixed

variable {P : InducedRegular.{a,b,d,0,e,0} F} {V : TwistedUnit P.R.space}
  {E : TwistChart U V} {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)
  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified C.O ε} {z : Base J Q}

local notation "γ₀" => W.point (P.L.q j.val)

/-- Geometric input at a positioned diagram, before constructing
the covering root table or the parabolic lift. -/
structure CoveredDiagram (z : Base J Q) where
  original : DiagramOriginalPinning T
  s : (firstPin Q).rootDatum.Base
  t : z.direction.secondPin.rootDatum.Base
  chamber : z.direction.IsAmbientChamber (original.refCoords Q s) t
  barred : z.direction.Barred t
  covers : barred.Covers s
  quasiSplit : IsQuasiSplit covers.h.group
  rows : (covers.tori (original.refCoords Q s)).Rows
  regular : DiagramReferenceRegular
    (covers.lie (original.refCoords Q s) (original.endoscopic Q s) rows)
    (original.refCoords Q s) Q.coordinate.ν γ₀

variable {W j}

def CoveredDiagram.roots (R : W.CoveredDiagram j z) : W.BarredRoots j z where
  s := R.s
  t := R.t
  barred := R.barred
  c := R.covers.a
  h := R.covers.h
  b₀ := R.covers.b
  v₀ := R.covers.v₀
  lie := R.covers.lie (R.original.refCoords Q R.s) (R.original.endoscopic Q R.s) R.rows
  coord := R.original.coord
  action := R.original.coord_action
  fixed _ := rfl
  projection := rfl
  borel := R.original.borel Q R.s
  cover := R.covers.parabolic (R.original.refCoords Q R.s) (R.original.endoscopic Q R.s)
    R.rows R.chamber (R.original.borel Q R.s) (RootPairing.Equiv.id _)
    R.original.coord_chart R.original.based R.regular
  quasiSplit := R.quasiSplit
  regular := R.regular

theorem CoveredDiagram.exists_matching (hp : D.HasPinning) (row : W.Row j)
    (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hn : D.HasRootNorms)
    {I : DiagramJordan D γ₀} (Z : W.PositionedDiagram j I)
    (f : RegularDiagramFibre C.O γ₀) (R : W.CoveredDiagram j Z.base) :
    ∃ S : Z.Matching hp, S.charts = R.roots.charts :=
  R.roots.exists_matching hp row classes hn Z f

end Unramified.PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted
