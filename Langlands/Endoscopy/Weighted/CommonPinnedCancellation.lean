import Langlands.Endoscopy.Weighted.CommonPinnedAction
import Langlands.Endoscopy.Weighted.CommonLift
import Langlands.Endoscopy.Weighted.DescentRows

/-! # Ramified cancellation on the measured faces of a common refinement -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i) (J : D₀.Refined)
namespace CoverMap
variable {N} (U₁ : N.CoverMap)
variable (ht : ∀ c, RegularTorus (Lie.targetMapLieHom U₁.cv.iR F (U₁.embed (J.point c))))

open GMFamily MeasureTheory QuotientIntegration MulAction SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology ActionOrbital
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

variable {A₁ : CentralizerArrangement.{0,w,m,e} (U₁.face.toLevi U₁.fits)}
  {D₂ : U₁.cv.TorusModel} {Z₂ : A₁.CoverCells D₂} {W₂ : Z₂.Heights}
  {m₂ : ∀ c, OrbitMeasure (groupHaar D₂.S)
    (stabilizer (rationalPoints U₁.cv.cover) ((U₁.representatives J ht).image c))}
  (N₂ : W₂.Measures (U₁.representatives J ht) m₂)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (C₁ : J.toShift.shifted.PinnedChart T₀)
  (t : A₁.faceIndices)

/-- Recover the Lie argument on the common cover by inverting the composite
    of the twist isomorphism and the face embedding on its image. -/
def readPinned : ((N₂.family (fun _ => J.lieFactor C₁)).W t).D.L → D₀.upper.lie :=
  Function.extend (U₁.embed.trans (Z₂.cell t).lieEmbedding) id (fun _ => 0)

theorem readPinned_point (c : J.Index) :
    U₁.readPinned J ht N₂ C₁ t (((N₂.family (fun _ => J.lieFactor C₁)).W t).D.point c) = J.point c :=
  (U₁.embed.trans (Z₂.cell t).lieEmbedding).injective.extend_apply id (fun _ => 0) (J.point c)

variable {N₁ : DiagramPinned F (SeparableClosure F)} [IsAffine N₁.group.X.left]
  (W₁ : LiePinnedCover D₀.upper N₁) {O₁ : LocalField.TopologicalData F C₁.L}
  {H₁ : LocalFieldIntegralModel F N₁.group} (T₁ : LiePinnedIntegral O₁ N₁ H₁)

/-- Transport of the measured terms is only needed for classes related by
    an integral point in the rational ambient torus. -/
def PinnedChanges (H₁ : LocalFieldIntegralModel F N₁.group) : Prop :=
  let B₃ := (N₂.family (fun _ => J.lieFactor C₁)).W t
  ∀ (z : N₁.integralPoints H₁) (c c' : J.Index),
    z.val • W₁.differential (J.point c) ∈ orbit W₁.rationalImage (W₁.differential (J.point c')) →
    Nonempty (B₃.D.TermTransport B₃.m c c')

variable [IsAffine D₀.upper.group.X.left] (face : W₁.Face)

include face in
theorem cancels_at (z : N₁.integralPoints H₁) (hz : C₁.multiplier W₁ T₁ z ≠ 1)
    (change : U₁.PinnedChanges J ht N₂ C₁ t W₁ H₁) :
    ((N₂.family (fun _ => J.lieFactor C₁)).W t).Cancels := by
  let B₃ := (N₂.family (fun _ => J.lieFactor C₁)).W t
  let f₁ := U₁.readPinned J ht N₂ C₁ t
  have hp : (fun c => f₁ (B₃.D.point c)) = J.point :=
    funext (U₁.readPinned_point J ht N₂ C₁ t)
  have rep : LieOrbitRepresentatives (rationalPoints D₀.upper.group)
      (stableToralClass D₀.upper.pin C₁.target.m.coverPoint) (fun c => f₁ (B₃.D.point c)) := by
    rw [hp, D₀.upper.stableToralClass_eq _ C₁.origin, ← J.toShift.stable_eq]
    exact J.reps
  have he : C₁.target.orbit.row B₃.D B₃.m f₁ B₃.scalar = B₃ := by
    have hf : (fun c => C₁.target.orbit.rationalFactor (f₁ (B₃.D.point c))) = B₃.factor := by
      funext c
      rw [show f₁ (B₃.D.point c) = _ from congrFun hp c]
      rfl
    unfold LieOrbitFactor.row
    rw [hf]
  suffices hh : (C₁.target.orbit.row B₃.D B₃.m f₁ B₃.scalar).Cancels by
    rw [he] at hh
    exact hh
  refine C₁.m.ambient_row_cancels_of_levi C₁.target.c C₁.q C₁.fold C₁.target.J C₁.Z W₁ face T₁
    C₁.origin B₃.D B₃.m f₁ B₃.scalar rep z hz ?_
  intro c c'
  rw [show f₁ (B₃.D.point c) = _ from congrFun hp c,
      show f₁ (B₃.D.point c') = _ from congrFun hp c']
  exact change z c c'

variable
  {D₁ K₁ B₁ : BasedDatum.{0,0,0}} {Γ₁ : Type} [Group Γ₁]
  {V₁ : Type u} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  {S₁ : EllipticRootBase D₁ K₁ B₁ Γ₁ V₁} {Y₁ : EllipticRootFamily S₁}
  {L₁ : S₁.Bar} {q : S₁.Lift}
  [Finite Γ₁] [FiniteDimensional ℝ V₁] (P₁ : I.Placed Y₁ L₁ q)
  (idx : B₁.I ≃ K₁.I)
  (hs : QuotientGroup.mk ((P₁.coordinates (Refined.full P₁ idx)).point C₁.q.s) = q.val)

include face hs T₁ in
/-- The ramified criterion for the measured row at the given face. -/
theorem pinned_cancels (hr : P₁.Ramified) (change : U₁.PinnedChanges J ht N₂ C₁ t W₁ H₁) :
    ((N₂.family (fun _ => J.lieFactor C₁)).W t).Cancels := by
  obtain ⟨z, _, hz, _⟩ := J.detects C₁ P₁ idx hs W₁ T₁ face hr
  exact U₁.cancels_at J ht N₂ C₁ t W₁ T₁ face z hz change

end CoverMap
end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
