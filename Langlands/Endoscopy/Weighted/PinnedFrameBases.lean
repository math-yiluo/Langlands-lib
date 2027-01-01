import Langlands.Endoscopy.Weighted.FrameCoverShiftData
import Langlands.Endoscopy.Weighted.PinnedFrameChart

/-! # Common integral models and matching chambers for a surviving family -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
open RationalLie GeometricLie ActionOrbital CentralProjection
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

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
  {S : Common K.realization i} {U₁ : K.pairs.Restriction i.val S.source}
  {k : {y // K.pairs.survives y}} (N : Attached S k)

namespace Attached.FrameTorus
variable (T₀ : FrameTorus U₁) (D₀ : T₀.Chamber)

/-- All source models are cut out inside the same diagram model. Factor
the fixed smaller Levi through each of them before changing twist. -/
theorem in_twist :
    IsIntersectedModel (U₁.f ≫ N.large) D₀.model N.models.model.model := by
  obtain ⟨a, ha⟩ := (S.model k).first.2.1
  obtain ⟨b, hb⟩ := (T₀.intersected D₀).2.1
  obtain ⟨c, hc⟩ := DiagramFixedSubtorusProof.closed_lift (f := U₁.f) a ha b hb rfl
  obtain ⟨q⟩ := (S.model k).comparison
  obtain ⟨d, hd⟩ := N.models.levi.2.1
  exact DiagramFixedSubtorusProof.intersected D₀.levi.1 (c.comp (q.toHom.comp d))
    (hc.comp ((IsClosedSubgroup.of_iso q.iso).comp hd))

def atTwist : IntegralLeviChamber N.models.model.model T₀.model (U₁.f ≫ N.large) T₀.t :=
  { D₀ with levi := T₀.in_twist N D₀ }

include D₀ in
theorem lattice_twist (v : Space U₁.H) :
    Lie.targetMapLinear (U₁.f ≫ N.large) F v ∈ RationalLie.lattice N.models.model.model ↔
      Lie.targetMapLinear (U₁.f ≫ S.source.twist.i) F v ∈ RationalLie.lattice D.M :=
  ((T₀.atTwist N D₀).mem_lattice_iff v).symm.trans (T₀.lattice D₀ v)

theorem maximal_twist : IsMaximallySplitMaximalTorus (T₀.t ≫ U₁.f ≫ N.large) := by
  obtain ⟨b, rfl⟩ := S.z.surjective k
  rw [← T₀.torus_eq N]
  exact (T₀.centralizerModel N).maximal

variable (B : FrameLeviCover (U₁.f ≫ N.large))

structure Bases where
  lower : T₀.Chamber
  cover : B.Chamber N.models.model.model T₀.t

def above : T₀.Bases N B := by
  refine ⟨D₀, Classical.choice ?_⟩
  obtain ⟨a, -⟩ := D₀.torus.2.1
  obtain ⟨b, -⟩ := (T₀.in_twist N D₀).2.1
  obtain ⟨C₁⟩ := B.exists_chamber N.models.model.reductive (T₀.maximal_twist N)
    T₀.model T₀.reductive ⟨a.comp b⟩
  exact ⟨C₁⟩

namespace Bases
variable {N T₀ B} (V₀ : T₀.Bases N B)

abbrev here := T₀.atTwist N V₀.lower
abbrev aligned := V₀.cover.matching V₀.here
abbrev p := V₀.aligned.upper
abbrev n := V₀.lower.lower
abbrev t := V₀.aligned.torusMap V₀.here

theorem extends_projection : Nonempty (V₀.aligned.pinning.model.Hom V₀.lower.model B.f) :=
  V₀.aligned.extends_projection V₀.here

theorem level :
    (D.M.integralPoints.comap (rationalPoints.map (U₁.f ≫ S.source.twist.i))).comap
      (rationalPoints.map B.f) = V₀.aligned.pinning.model.integralPoints := by
  rw [← (T₀.intersected V₀.lower).2.2.1]
  exact V₀.aligned.level_preimage V₀.here

theorem projects : V₀.p.pin.inclusion ≫ B.f = CommGroupScheme.groupHom V₀.t ≫ V₀.n.pin.inclusion :=
  V₀.aligned.projects V₀.here

variable {m₀ a₀ h₀ b₀ g₀ : DiagramPinned F (SeparableClosure F)}
  {L₀ : DiagramLieData m₀ a₀ h₀ b₀ g₀}

def shift {I₀ : DiagramInnerData L₀ V₀.p} (E₀ : I₀.CenterExtension V₀.n V₀.t) :
    DiagramShiftData I₀ V₀.n :=
  E₀.shift (V₀.cover.matchedRoots V₀.here) (V₀.aligned.ambient V₀.here) V₀.projects

theorem based {I₀ : DiagramInnerData L₀ V₀.p} (E₀ : I₀.CenterExtension V₀.n V₀.t) :
    (V₀.shift E₀).Based :=
  E₀.based _ _ _ (V₀.cover.matched_simple V₀.here)

end Bases
end Attached.FrameTorus

namespace Descent.Covers
variable {R : K.Descent i} (H : R.Covers)

/-- The aligned chambers at the original covering projection. -/
structure Bases where
  torus : Attached.FrameTorus R.placement.lower
  pair : torus.Bases (H.attached i) H.base.cover

theorem exists_bases (hl : H.Levels) : Nonempty H.Bases := by
  obtain ⟨T₁⟩ := R.levels_iff.mp ⟨H, hl⟩
  obtain ⟨D₁⟩ := T₁.exists_chamber
  exact ⟨T₁, T₁.above (H.attached i) D₁ H.base.cover⟩

namespace Bases
variable {H} (V₀ : H.Bases) (y : {k // K.pairs.survives k})

def other : V₀.torus.Bases (H.attached y) (H.realization y).cover :=
  V₀.torus.above (H.attached y) V₀.pair.lower (H.realization y).cover

theorem same_lower : (V₀.other y).lower = V₀.pair.lower := rfl

theorem same_level : (V₀.other y).aligned.pinning.model.integralPoints =
    V₀.pair.aligned.pinning.model.integralPoints :=
  (V₀.other y).level.symm.trans V₀.pair.level

end Bases
end Descent.Covers
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
