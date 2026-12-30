import Langlands.Endoscopy.Weighted.DiagramFrameExponential
import Langlands.Endoscopy.Weighted.PinnedExponentialRow
import Langlands.Endoscopy.Weighted.PinnedFrameCovers

/-! # The pinned exponential position at a frame survivor -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open RationalLie GeometricLie ActionOrbital CentralProjection
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option synthInstance.maxHeartbeats 230000

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  {S : Common K.realization i} (U₁ : K.pairs.Restriction i.val S.source)
  {b : Fin (Nat.card {k // K.pairs.survives k})} (N : Attached S (S.z b))

namespace Attached
local notation "Ω" => SeparableClosure F

/-- Identify the smaller Levi and the shifted lower group over the attached
centralizer, with the base Lie vector and covering exponential specified. -/
structure PositionChart where
  L₁ : CentralizerLevi N.models.model
  Cv : CentralizerCover L₁
  torus : Cv.TorusModel
  M : DiagramPinned F (SeparableClosure F)
  H : DiagramPinned F (SeparableClosure F)
  [affM : IsAffine M.group.X.left]
  [affH : IsAffine H.group.X.left]
  u : Space M.group
  shift : ShiftedClass M u
  pinned : LiePinnedCover M H
  level : LocalFieldIntegralModel F H.group
  action : PinnedCoverAction torus pinned level
  low : shift.n.group ≅ L₁.R
  cover : action.e.hom ≫ Cv.πR = shift.D.f ≫ low.hom
  e : U₁.H ≅ shift.n.group
  base : Lie.targetMapLinear e.hom F U₁.x = shift.basePoint
  square : e.hom ≫ low.hom ≫ L₁.l ≫ L₁.p = U₁.f ≫ N.large
  upper : DiagramExponential M.group
  domain : -(GeometricLie.extend Ω M.group u).val ∈ upper.domain

namespace PositionChart
attribute [instance] affM affH
variable {U₁ N} (B : PositionChart U₁ N)

theorem ambient : B.e.hom ≫ B.low.hom ≫ B.L₁.rM = S.lowerMap U₁ (S.z b) := by
  have : Mono m.hom.hom := T.isClosedSubgroup_hom.mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono m.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
  have h := congrArg (fun f => f ≫ N.point.incl) B.square
  simp only [Category.assoc, B.L₁.inLevi, large, N.models.square] at h
  simpa only [Common.lowerMap, Category.assoc] using
    congrArg (fun f => f.hom.hom) h

def chart : S.ShiftChart U₁ b B.shift (B.low.hom ≫ B.L₁.rM) where
  e := B.e
  base := B.base
  square := B.ambient
  upper := B.upper
  domain := B.domain

theorem vector (u : Space U₁.H) :
    B.L₁.exponentialVector B.low.hom (Lie.targetMapLinear B.e.hom F u) =
      Lie.targetMapLinear (U₁.f ≫ N.large) F u := by
  have h := congrArg (fun f => Lie.targetMapLinear f F u) B.square
  simp only [Lie.targetMapLinear_comp B.e.hom (B.low.hom ≫ B.L₁.l ≫ B.L₁.p),
    Lie.targetMapLinear_comp B.low.hom (B.L₁.l ≫ B.L₁.p), LinearMap.comp_apply] at h
  exact h

theorem range : B.chart.row.incl.range ≤ (S.lowerFamily U₁).classes.N b ∧
    (S.lowerFamily U₁).classes.N b ≤
      (E.ambient.toMonoidHom.comp (rationalPoints.map N.point.incl)).range := by
  rw [((S.lowerFamily U₁).groups b).2, ← (S.family.groups b).2, ← N.neutral_range]
  constructor
  · rintro _ ⟨g, rfl⟩
    obtain ⟨a, rfl⟩ := (rationalPoints.mapEquiv B.e).surjective g
    refine ⟨rationalPoints.map U₁.f a, ?_⟩
    change E.ambient (rationalPoints.map N.point.incl (rationalPoints.map N.large
      (rationalPoints.map U₁.f a))) = E.ambient (rationalPoints.map m
        (rationalPoints.map (B.low.hom ≫ B.L₁.rM) (rationalPoints.map B.e.hom a)))
    have h := congrArg (fun f => f ≫ N.point.incl) B.square
    simp only [Category.assoc, B.L₁.inLevi] at h
    have ha := congrArg (fun f => E.ambient (rationalPoints.map f a)) h.symm
    simpa only [rationalPoints.map_comp_apply] using ha
  · rintro _ ⟨g, rfl⟩
    exact ⟨rationalPoints.map N.large g, rfl⟩

/-- Centrality is tested in the whole connected centralizer, and regularity
on the image of each of the original smaller Levi representatives. -/
def position
    (hc : ∀ z : Space N.point.D, ⁅B.L₁.exponentialVector B.low.hom B.shift.Z, z⁆ = 0)
    (hr : ∀ q, RegularTorus (Lie.targetMapLinear (U₁.f ≫ N.large) F (U₁.point q))) :
    ExponentialPosition J L (S.lowerFamily U₁).classes b where
  P := N.point
  C := N.models.model
  L := B.L₁
  Cv := B.Cv
  torus := B.torus
  M := B.M
  N := B.H
  Y := B.u
  shift := B.shift
  V₁ := B.pinned
  H₁ := B.level
  action := B.action
  low := B.low
  square := B.cover
  row := B.chart.row
  group := rfl
  origin := (S.torsionLift b).property.trans N.origin.symm
  range := B.range
  central := hc
  regular q := by
    change RegularTorus (B.L₁.exponentialVector B.low.hom
      (Lie.targetMapLinear B.e.hom F (U₁.point q)))
    rw [B.vector]
    exact hr q

end PositionChart
end Attached
end PinnedLevi.GeometricTarget.CompactFamily
end Langlands.Endoscopy.Weighted.Unramified
