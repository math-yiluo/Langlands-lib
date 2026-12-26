import Langlands.Endoscopy.Weighted.CoverRamifiedAction
import Langlands.Endoscopy.Weighted.TwistPresentation
import Langlands.Endoscopy.Weighted.LeviCompactPermutation
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieAmbient

/-! # Cancellation for covering Levi diagrams with nontrivial barred inertia -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s u l z a' b' i' j' k'

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

variable {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,w',0} F}
  {q : Q.L.rows.regular}

open Nonstandard GeometricLie StableOrbit LocalDuality GaloisPointComparison TwistedConjugacy
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TwistPresentation
variable {S : SurvivingClasses Q q J} {y : Fin n} (T : TwistPresentation.{v,w,w',k,a,b,d,s} S y)

/-- Pinned coordinates for a twist at a ramified barred parameter. The
matching torus may split over a ramified extension. The integral structure
is imposed on the ambient adjoint model. -/
structure RamifiedData where
  M : DiagramPinned F (SeparableClosure F)
  N : DiagramPinned F (SeparableClosure F)
  [affM : IsAffine M.group.X.left]
  [affN : IsAffine N.group.X.left]
  Y : Space M.group
  T₀ : CommGroupScheme (Spec (CommRingCat.of F))
  Δ : CoveringLevi.PinnedLieTarget M Y T₀
  V : LiePinnedCover M N
  face : V.Face
  H₀ : LocalFieldIntegralModel F N.group
  O : LocalField.TopologicalData F Δ.L
  integral : LiePinnedIntegral O N H₀
  action : PinnedCoverAction T.D V H₀
  p : T.X₀.I → Space M.group
  points : ∀ c, T.X₀.point c = action.embed (p c)
  origin : Y ∈ stableToralClass M.pin Δ.m.coverPoint
  representatives : LieOrbitRepresentatives (rationalPoints M.group)
    (stableToralClass M.pin Δ.m.coverPoint) p
  factors : T.factor = fun c => Δ.orbit.rationalFactor (p c)
  first : HasDiagramFirstRoots Δ.C (Δ.R.point Δ.m.ε) Δ.q.s
  inertia : Δ.J.barredInertia O ≠ 1

namespace RamifiedData
attribute [instance] affM affN
variable {T} (D : T.RamifiedData)
  {W : T.Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar T.D.S)
    (stabilizer (rationalPoints T.Cv.cover) (T.X₀.image c))} (N₂ : W.Measures T.X₀ m)
  (t : T.A.faceIndices)

/-- Invert the face embedding on representatives, extending by zero. -/
def read : ((N₂.family (fun _ => T.factor)).W t).D.L → Space D.M.group :=
  Function.extend (D.action.embed.trans (T.Z.cell t).lieEmbedding) id (fun _ => 0)

theorem read_point (c : T.X₀.I) :
    D.read N₂ t (((N₂.family (fun _ => T.factor)).W t).D.point c) = D.p c := by
  change D.read N₂ t ((T.Z.cell t).lieEmbedding (T.X₀.point c)) = _
  rw [D.points]
  exact (D.action.embed.trans (T.Z.cell t).lieEmbedding).injective.extend_apply id (fun _ => 0) (D.p c)

include D in
/-- A single integral point suffices for every face and every system
of covering measures obtained from the class charts. -/
theorem ramified : T.Ramified := by
  obtain ⟨g, hg, _⟩ := D.Δ.m.exists_cover_torus_multiplier_of_levi D.Δ.c D.Δ.q D.Δ.h D.Δ.J
    D.Δ.Z D.V.levi D.integral D.first D.inertia
  intro W m N₂ hn t
  have hm := hn.motionInvariant T.volume T.Z
  let B₃ := (N₂.family (fun _ => T.factor)).W t
  let f₁ := D.read N₂ t
  have hp : (fun c => f₁ (B₃.D.point c)) = D.p := funext (D.read_point N₂ t)
  have rep : LieOrbitRepresentatives (rationalPoints D.M.group)
      (stableToralClass D.M.pin D.Δ.m.coverPoint) (fun c => f₁ (B₃.D.point c)) := by
    rw [hp]
    exact D.representatives
  have he : D.Δ.orbit.row B₃.D B₃.m f₁ B₃.scalar = B₃ := by
    have hf : (fun c => D.Δ.orbit.rationalFactor (f₁ (B₃.D.point c))) = B₃.factor := by
      change _ = T.factor
      rw [D.factors]
      funext c
      rw [show f₁ (B₃.D.point c) = _ from congrFun hp c]
    unfold LieOrbitFactor.row
    rw [hf]
  suffices hh : (D.Δ.orbit.row B₃.D B₃.m f₁ B₃.scalar).Cancels by
    rw [he] at hh
    exact hh
  refine D.Δ.m.ambient_row_cancels_of_levi D.Δ.c D.Δ.q D.Δ.h D.Δ.J D.Δ.Z D.V D.face D.integral
    D.origin B₃.D B₃.m f₁ B₃.scalar rep g hg ?_
  intro c c'
  rw [show f₁ (B₃.D.point c) = _ from congrFun hp c,
      show f₁ (B₃.D.point c') = _ from congrFun hp c']
  exact fun h => D.action.transport D.p D.points N₂ D.face hm g c c' h t

end RamifiedData

/-- The group sum vanishes without any identification of the constants
multiplying the factors at different twists. -/
theorem transferred_zero [∀ y, Fintype (J y)]
    (U : ∀ y, TwistPresentation.{v,w,w',k,a,b,d,s} S y)
    (D : ∀ y, (U y).RamifiedData) : (Q.sums q).transferred = 0 := by
  obtain ⟨I, inst, W, hW, hc⟩ := cancellation U fun y => (D y).ramified
  exact (LieDescentRow.sum_eq W hW).trans
    (Finset.sum_eq_zero fun i _ => (W i).value_zero (hc i))

end TwistPresentation
end Unramified
end Langlands.Endoscopy.Weighted
