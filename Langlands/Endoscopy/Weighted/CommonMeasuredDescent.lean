import Langlands.Endoscopy.Weighted.CommonAdjointModels
import Langlands.Endoscopy.Weighted.CoverCellMeasures
import Langlands.Endoscopy.Weighted.CommonPinnedFactors
import Langlands.Endoscopy.Weighted.CommonPresentation

/-! # Descent and transport for the common pinned factor -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme

namespace Unramified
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

variable {N₁ : DiagramPinned F (SeparableClosure F)}
  (W₁ : LiePinnedCover D₀.upper N₁) {H₁ : LocalFieldIntegralModel F N₁.group}

namespace AdjointModel
variable {J U₁ ht W₁} (B₂ : U₁.AdjointModel W₁ D₂ H₁) (J ht)

include B₂ in
/-- Change of variables for the measures induced by descent. -/
theorem changes_of_motion (face : W₁.Face) (hm : MotionInvariant Z₂ m₂) :
    U₁.PinnedChanges J ht N₂ C₁ t W₁ H₁ := by
  intro g c c' h
  obtain ⟨z, hz⟩ := g.property.1
  have htor : H₁.integralPointMap z ∈ (rationalPoints.map N₁.pin.inclusion).range :=
    hz.symm ▸ g.property.2
  have he := B₂.quotient.fixes z (B₂.lift face) _ A₁.V.centralizer htor
  obtain ⟨a, ha⟩ := B₂.correction J ht z c c' (by rw [hz]; exact h)
  exact ⟨(adjointRestriction B₂.quotient z he Z₂ t).ofMotionInvariant N₂ a ha hm⟩

end AdjointModel

variable (R₁ : J.Factors C₁) (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
  (hn : P.L.NeutralConjugacy) (hgeo : DiagramGeometricExpStatement.{0})
  (T : ∀ q, U₁.StandardChart J ht ω R₁.κ q) (V₁ : U₁.LevelData ω)
  (decomposition : HasExponentialDecomposition M₀ (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space))
  (Z₃ : A₁.CoverCells D₂)
  (evaluation : ∀ q (O₁ : OrbitPair D₀.family.classes E (T q).chart), CompactUnit O₁.original.dh →
    (U₁.level J ht ω R₁.κ hgeo T V₁ q).Evaluation Z₃ O₁)

/-- Presentation of one twist using the common Lie factor and the
scalar calculated at this twist's base point. -/
def pinnedPresentation : TwistPresentation D₀.family.classes i :=
  U₁.presentation J ht ω R₁.κ hgeo T V₁ decomposition Z₃ evaluation (J.lieFactor C₁)
    (R₁.compare ω hω hn i)

/-- Every choice of descent measures on this twist admits the changes
of variables supplied by the integral adjoint model. -/
theorem changes_of_normalized (B₂ : U₁.PinnedModels D₂)
    (h₃ : ClassChart.NormalizedAt (B₀ := U₁.alignment J ht ω R₁.κ) (y := i)
      (D := D₂) (fun q => (T q).chart) m₂) :
    U₁.PinnedChanges J ht N₂ C₁ t B₂.cover B₂.model :=
  B₂.adjoint.changes_of_motion J ht N₂ C₁ t B₂.face
    (h₃.motionInvariant (fun q => (T q).unit) Z₂)

end CoverMap
end Attached
end CommonTwists
end Unramified
end Langlands.Endoscopy.Weighted
