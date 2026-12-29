import Langlands.Endoscopy.Weighted.DiagramFramePlacement
import Langlands.Endoscopy.Weighted.DiagramFrameLieComparison

/-! # Descent at a surviving twist of an arbitrary rational frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 230000

namespace Unramified.PinnedLevi.GeometricTarget.CompactFamily
open GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}
  {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  (K : W.CompactFamily j hp I x Q) (i : {k // K.pairs.survives k})

/-- A single endoscopic split component, smaller Levi and stable parameter,
based at one survivor and used at every survivor. -/
structure Descent where
  common : Common K.realization i
  endoscopic : Q.Endoscopic I
  regular : (Lie.elementCentralizer endoscopic.E (endoscopic.parameter K.log).toMul).IsRepresentedBy
    endoscopic.b
  direction : endoscopic.Direction K.log
  place : K.parameter.TorusAt common.source common.member
  placement : DiagramFrame.Logarithm.Parameter.TorusAt.Placement (V := K.pairs) (i := i.val)
    place direction.a

theorem exists_descent (hn : D.HasRootNorms) : Nonempty (K.Descent i) := by
  obtain ⟨S⟩ := K.exists_common hn i
  have hb := (D.bounds_of_norms T hn).2
  obtain ⟨B⟩ := K.log.exists_endoscopic hb K.joins
  obtain ⟨R⟩ := B.exists_direction K.log
  obtain ⟨t⟩ := K.parameter.exists_torusAt S.source S.member
  obtain ⟨M⟩ := t.exists_placement (V := K.pairs) (i := i.val) R.a R.split
  exact ⟨⟨S, B, B.regular K.log hb K.joins, R, t, M⟩⟩

namespace Descent
open MulAction RationalLie
attribute [local instance] DiagramFrame.affineS DiagramFrame.affineW DiagramFrame.affineU
variable {K i} (R : K.Descent i)
local notation "H₁" => R.common.source.twist.D
local notation "M₁" => R.placement.lower
local instance affSource : IsAffineHom (H₁).X.hom := R.common.source.red.isAffineHom

theorem centralizer : (torusCentralizer (R.endoscopic.z ≫ K.log.norm.r ≫ R.place.j)).IsRepresentedBy
    (M₁).f := by
  rw [← R.direction.centralizer, ← R.placement.identifies]
  exact (M₁).centralizer

theorem parameter : IsMaximalTorus R.placement.torus ∧
    (Lie.elementCentralizer (M₁).H (M₁).x.toMul).IsRepresentedBy R.placement.torus ∧
    Lie.targetMapLinear R.placement.torus F (K.log.norm.j K.log.Y) = (M₁).x ∧
    Lie.targetMapLinear (M₁).f F (M₁).x = R.common.member.val :=
  ⟨R.placement.maximal, R.placement.full, R.placement.parameter_eq, R.placement.image⟩

/-- The bijection of rational orbits induced by the inclusion. -/
def classes : (M₁).Classes ≃ K.parameter.classIndices R.common.source R.common.member :=
  (M₁).quotientEquiv R.common.member

theorem classes_iff (q : (M₁).Classes) (s : K.parameter.classIndices R.common.source R.common.member) :
    R.classes q = s ↔ Lie.targetMapLinear (M₁).f F ((M₁).point q) ∈
      orbit (rationalPoints (H₁)) (K.parameter.classAt R.common.source R.common.member s) :=
  (M₁).quotientEquiv_iff R.common.member q s

variable {k : {y // K.pairs.survives y}} (N : Attached R.common k)

/-- Refine one and the same smaller stable orbit inside each actual
connected ambient centralizer. -/
theorem exists_refinement : Nonempty ((M₁).Refinement ((M₁).f ≫ N.large)) := by
  obtain ⟨_, _, hz, hj⟩ := N.large_levi
  obtain ⟨_, _, hb, hm⟩ := FrameLeviCover.nested N.reductive hz hj (M₁).split (M₁).centralizer
  exact (M₁).exists_refinement N.reductive hb hm

local notation "Wₖ" => R.common.model k
local instance affTarget : IsAffineHom (Wₖ).H.X.hom :=
  (IsConnectedReductive.of_iso (Wₖ).q.symm R.common.source.red).isAffineHom

/-- The shifted representative in target integral coordinates belongs
to the orbit labelled by the underlying ordinary rational class. -/
theorem target_label (B : (M₁).Refinement ((M₁).f ≫ N.large)) (c : B.Index) :
    Lie.targetMapLinear (Wₖ).q.hom F (Lie.targetMapLinear (M₁).f F (B.lift.shift (B.point c))) ∈
      orbit (rationalPoints (Wₖ).H) (R.common.targetRep k ((M₁).equiv c.1)) := by
  obtain ⟨g, hg⟩ := B.label c
  refine ⟨rationalPoints.map (Wₖ).q.hom g, ?_⟩
  exact (GeometricLie.target_smul (H₁) (Wₖ).q.hom g _).symm.trans
    (congrArg (Lie.targetMapLinear (Wₖ).q.hom F) hg)

end Descent
end Unramified.PinnedLevi.GeometricTarget.CompactFamily
end Langlands.Endoscopy.Weighted
