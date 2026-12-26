import Langlands.Endoscopy.Weighted.CommonCellAction
import Langlands.Endoscopy.Weighted.PinnedLeviExtension
import Langlands.Endoscopy.Weighted.CoverPinnedModel
import Langlands.Endoscopy.Weighted.PinnedInertia

/-! # The integral adjoint model of each twist -/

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
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i)
namespace CoverMap
variable {N} (U₁ : N.CoverMap)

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

variable {D₂ : U₁.cv.TorusModel}

/-- The integral maximal torus of the cover factors through the chosen
pinning of the common Levi. -/
def PinnedPosition (D₂ : U₁.cv.TorusModel) : Prop :=
  ∃ t : D₂.torus.toGrp ⟶ D₀.upper.pin.torus.toGrp,
    D₂.tR = t ≫ D₀.upper.pin.inclusion ≫ U₁.e.hom

/-- The integral quotient and the splitting stage can be chosen before
specifying any of the regular representatives or any face of the weight. -/
structure PinnedModels (D₂ : U₁.cv.TorusModel) where
  target : DiagramPinned F Ω
  cover : LiePinnedCover D₀.upper target
  face : cover.Face
  model : LocalFieldIntegralModel F target.group
  adjoint : U₁.AdjointModel cover D₂ model
  pinning : LiePinnedModel target model
  stage : pinning.SplitStage

private theorem preimage : ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ U₁.cv.cover,
    (Dynamic.centralizer χ).IsRepresentedBy (U₁.e.hom ≫ U₁.cv.iR) := by
  have hr : ((SubgroupFunctor.range N.small).comap (U₁.cv.πD ≫ U₁.cv.d)).IsRepresentedBy
      (U₁.e.hom ≫ U₁.cv.iR) := by
    rw [← U₁.face.comp]
    have hr := U₁.cv.representsR
    refine ⟨?_, (SubgroupFunctor.range_iso_comp U₁.e _).trans hr.2⟩
    have : Mono U₁.cv.iR.hom.hom := hr.1
    have : IsIso U₁.e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso U₁.e).hom)
    rw [Grp.comp_hom_hom]
    infer_instance
  obtain ⟨ν, hν, _⟩ := CoverPreimage.exists_preimage_cocharacter U₁.cv.isCover _
    U₁.face.centralizer hr
  exact ⟨_, hν⟩

theorem exists_pinnedModels (ext : PinnedLeviExtensionStatement) (pos : U₁.PinnedPosition D₂) :
    Nonempty (U₁.PinnedModels D₂) := by
  obtain ⟨χ, hχ⟩ := U₁.preimage
  have hs := U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  obtain ⟨N₁, V₁, j₁, hj, ⟨d⟩, he⟩ := ext _ D₀.upper _ χ hs D₀.face.face.chamber hχ
  have hπ := V₁.isogeny.iso_comp j₁
  have ha := Weighted.CoverLieMotion.adjoint_of_isogeny hπ hs V₁.adjoint
  obtain ⟨H₁, Q₁, hq⟩ := RationalLie.CoverLieMotion.exists_common U₁.cv.isCover D₂.hom
    N.models.model.reductive D₂.reductive ha
  have hcomm : U₁.e.hom ≫ U₁.cv.iR ≫ (U₁.cv.πD ≫ U₁.cv.d) ≫ Q₁.p = V₁.i ≫ V₁.π := by
    rw [hq, ← Category.assoc U₁.e.hom, ← Category.assoc, hj]
  obtain ⟨b, hb⟩ := pos
  let l : D₂.torus ⟶ N₁.pin.torus := Additive.ofMul b ≫ V₁.torus
  have hl : (D₂.tR ≫ U₁.cv.iR) ≫ j₁.hom ≫ V₁.π =
      CommGroupScheme.groupHom l ≫ N₁.pin.inclusion := by
    rw [hb]
    simp only [Category.assoc]
    rw [← Category.assoc U₁.e.hom _ (j₁.hom ≫ V₁.π), ← Category.assoc _ j₁.hom, hj, he]
    exact (Category.assoc b _ _).symm
  have ht := IsIsogeny.isIsogeny_torusRestriction hs.isConnectedReductive
    V₁.adjoint.isSemisimple.isConnectedReductive D₂.maximal N₁.maximal_ground _
    hπ.isIsogeny l hl
  rw [← hq] at hl
  obtain ⟨p₁⟩ := LiePinnedModel.of_isogeny Q₁.original.isReductive_target D₂.torusModel
    D₂.torusReductive (D₂.torusIntegral.comp (D₂.hom.comp Q₁.q)) _ ht hl
  exact ⟨N₁, V₁, d, H₁, ⟨Q₁, hcomm⟩, p₁, p₁.exists_stage.some⟩

end CoverMap
end Attached
end CommonTwists
end Unramified
end Langlands.Endoscopy.Weighted
