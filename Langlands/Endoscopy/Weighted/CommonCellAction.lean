import Langlands.Endoscopy.Weighted.CoverCellRestriction
import Langlands.Endoscopy.Weighted.CommonPinnedCancellation
import Langlands.Endoscopy.Weighted.PinnedAdjointAction
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # Measured changes of class at a common twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme

/-- A flat local lift of the adjoint torus lies in the covering Levi by
the geometric preimage property of the pinned face. -/
theorem LiePinnedCover.Face.through_levi {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K} {V : LiePinnedCover M N} (d : V.Face) :
    ∃ (U : GroupScheme (Spec (CommRingCat.of F))) (f : U ⟶ N.pin.torus.toGrp) (l : U ⟶ M.group),
      Flat f.hom.hom.left ∧ Surjective f.hom.hom.left ∧
      l ≫ V.i ≫ V.π = f ≫ N.pin.inclusion := by
  have ht : IsTorus N.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, N.pin.isSplitTorus⟩
  have : IsAffineHom V.ambient.X.hom := V.semisimple.isConnectedReductive.isAffineHom
  obtain ⟨T, a, f, _, hcl, hf, ha⟩ := V.isogeny.exists_isogeny_torus_lift N.pin.torus N.pin.inclusion
    ht N.closed_torus
  let b := algebraBaseMap F K
  have : Flat b := (fieldExtension_fpqc F K).2.1
  have : Surjective b := (fieldExtension_fpqc F K).1
  have : QuasiCompact b := (fieldExtension_fpqc F K).2.2
  have : Mono V.i.hom.hom := V.closed.mono_overHom
  have : Mono a.hom.hom := hcl.mono_overHom
  have hle : SubgroupFunctor.range a ≤ SubgroupFunctor.range V.i := by
    apply SubgroupFunctor.le_range_of_baseChange_le b V.i
    rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, d.preimage]
    apply (SubgroupFunctor.range_comp_le_iff _ _ _).mp
    rw [← Functor.map_comp, ha, Functor.map_comp]
    exact (SubgroupFunctor.range_comp_le _ _).trans
      (range_le_centralizer_groupHom_comp N.pin.toSplitPinning.inclusion d.ν)
  exact ⟨T.toGrp, f, SubgroupFunctor.factorOfRangeLE hle, hf.2.1, hf.2.2,
    by rw [← Category.assoc, SubgroupFunctor.factorOfRangeLE_comp, ha]⟩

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

/-- A common integral adjoint quotient, compared with the pinned map
only on the actual common covering Levi. -/
structure AdjointModel (D₂ : U₁.cv.TorusModel) (H₁ : LocalFieldIntegralModel F N₁.group) where
  quotient : CoverLieMotion.CommonAdjoint D₂.hom H₁
  commutes : U₁.e.hom ≫ U₁.cv.iR ≫ (U₁.cv.πD ≫ U₁.cv.d) ≫ quotient.p = W₁.i ≫ W₁.π

namespace AdjointModel
variable {J U₁ ht W₁} (B₂ : U₁.AdjointModel W₁ D₂ H₁)

theorem isogeny : IsCentralIsogeny ((U₁.cv.πD ≫ U₁.cv.d) ≫ B₂.quotient.p) := by
  have hs := U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have hq := B₂.quotient.cover.fieldQuotient (Spec.algebraMap ↥𝒪[F] F)
  apply (isCentralIsogeny_iso_comp_iff _ D₂.S.genericIso).mp
  rw [← (D₂.hom.comp B₂.quotient.q).generic_comm]
  exact (hq.isCentralIsogeny (IsSemisimple.of_iso D₂.S.genericIso hs)).comp_iso H₁.genericIso

def lift (d : W₁.Face) : B₂.quotient.TorusLift
    ((U₁.face.toLevi U₁.fits).l ≫ (U₁.face.toLevi U₁.fits).p) N₁.pin.inclusion := by
  apply Classical.choice
  obtain ⟨U, f, l, hf, hs, hl⟩ := d.through_levi
  refine ⟨⟨U, f, hf, hs, l ≫ U₁.e.hom ≫ U₁.cv.πR, ?_⟩⟩
  have hx := congrArg (fun u => u ≫ B₂.quotient.p) U₁.cv.leviMap
  simp only [Category.assoc] at hx
  have hy := B₂.commutes
  simp only [Category.assoc] at hy
  simp only [Category.assoc, hx, hy, hl]

theorem compatibility (Y : D₀.upper.lie) :
    Lie.targetMapLinear ((U₁.cv.πD ≫ U₁.cv.d) ≫ B₂.quotient.p) F
      (Lie.targetMapLieHom U₁.cv.iR F (U₁.embed Y)) = W₁.differential Y := by
  change Lie.targetMapLinear _ F (Lie.targetMapLinear U₁.cv.iR F
    (Lie.targetMapLinear U₁.e.hom F Y)) = Lie.targetMapLinear (W₁.i ≫ W₁.π) F Y
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← LinearMap.comp_apply,
    ← Lie.targetMapLinear_comp, B₂.commutes]

variable (J ht)

include B₂ in
theorem correction (z : H₁.integralSections) (c c' : J.Index)
    (h : H₁.integralPointMap z • W₁.differential (J.point c) ∈
      orbit W₁.rationalImage (W₁.differential (J.point c'))) :
    ∃ a : rationalPoints U₁.cv.leviSc, rationalPoints.map U₁.cv.iR a •
      (B₂.quotient.motion z).φ ((U₁.representatives J ht).image c) = (U₁.representatives J ht).image c' := by
  obtain ⟨⟨_, b, rfl⟩, hb⟩ := h
  change rationalPoints.map (W₁.i ≫ W₁.π) b • W₁.differential (J.point c') = _ at hb
  rw [← W₁.differential_smul] at hb
  have he : (B₂.quotient.motion z).φ ((U₁.representatives J ht).image c) =
      Lie.targetMapLieHom U₁.cv.iR F (U₁.embed (b • J.point c')) := by
    apply LiePinnedCover.injective_of_semisimple
      U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple B₂.isogeny
    rw [B₂.quotient.differential, B₂.compatibility, hb]
    exact congrArg (fun x => H₁.integralPointMap z • x) (B₂.compatibility (J.point c))
  refine ⟨(rationalPoints.map U₁.e.hom b)⁻¹, ?_⟩
  rw [he]
  change _ • Lie.targetMapLieHom U₁.cv.iR F (Lie.targetMapLieHom U₁.e.hom F (b • J.point c')) = _
  rw [← LeviDescentActual.smul_targetMapLieHom, ← LeviDescentActual.smul_targetMapLieHom,
    map_inv, inv_smul_smul]
  rfl

include B₂ in
theorem changes (face : W₁.Face) (hm : (N₂.row t).Standard) :
    U₁.PinnedChanges J ht N₂ C₁ t W₁ H₁ := by
  intro g c c' h
  obtain ⟨z, hz⟩ := g.property.1
  have htor : H₁.integralPointMap z ∈ (rationalPoints.map N₁.pin.inclusion).range :=
    hz.symm ▸ g.property.2
  have he := B₂.quotient.fixes z (B₂.lift face) _ A₁.V.centralizer htor
  obtain ⟨a, ha⟩ := B₂.correction J ht z c c' (by rw [hz]; exact h)
  exact ⟨adjointTransport B₂.quotient z he t N₂ hm a ha⟩

end AdjointModel
end CoverMap
end Attached
end CommonTwists
end Unramified
end Langlands.Endoscopy.Weighted
