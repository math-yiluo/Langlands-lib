import Langlands.Endoscopy.Weighted.CommonCellAction
import Langlands.Endoscopy.Weighted.CoverCellMeasures

/-! # Integral action on covering cells with an arbitrary matching torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {M₁ N₁ : DiagramPinned F (SeparableClosure F)}
  {H₁ : LocalFieldIntegralModel F N₁.group} {W₁ : LiePinnedCover M₁ N₁}

/-- The comparison of the pinned and geometric covering Levis, made
before imposing any inertia condition on the endoscopic diagram. -/
structure PinnedCoverAction (D : Cv.TorusModel) (W₁ : LiePinnedCover M₁ N₁)
    (H₁ : LocalFieldIntegralModel F N₁.group) where
  e : M₁.group ≅ Cv.leviSc
  quotient : CoverLieMotion.CommonAdjoint D.hom H₁
  commutes : e.hom ≫ Cv.iR ≫ (Cv.πD ≫ Cv.d) ≫ quotient.p = W₁.i ≫ W₁.π

namespace PinnedCoverAction
variable (B₂ : PinnedCoverAction D W₁ H₁)

def embed : Space M₁.group ↪ Space Cv.leviSc := (Lie.targetEquiv B₂.e F).toEmbedding

omit [CharZero F] in
theorem isogeny : IsCentralIsogeny ((Cv.πD ≫ Cv.d) ≫ B₂.quotient.p) := by
  have hs := Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have hq := B₂.quotient.cover.fieldQuotient (Spec.algebraMap ↥𝒪[F] F)
  apply (isCentralIsogeny_iso_comp_iff _ D.S.genericIso).mp
  rw [← (D.hom.comp B₂.quotient.q).generic_comm]
  exact (hq.isCentralIsogeny (IsSemisimple.of_iso D.S.genericIso hs)).comp_iso H₁.genericIso

def lift (d : W₁.Face) : B₂.quotient.TorusLift
    (L.l ≫ L.p) N₁.pin.inclusion := by
  apply Classical.choice
  obtain ⟨U, f, l, hf, hs, hl⟩ := d.through_levi
  refine ⟨⟨U, f, hf, hs, l ≫ B₂.e.hom ≫ Cv.πR, ?_⟩⟩
  have hx := congrArg (fun u => u ≫ B₂.quotient.p) Cv.leviMap
  simp only [Category.assoc] at hx
  have hy := B₂.commutes
  simp only [Category.assoc] at hy
  simp only [Category.assoc, hx, hy, hl]

omit [CharZero F] in
theorem compatibility (Y : Space M₁.group) :
    Lie.targetMapLinear ((Cv.πD ≫ Cv.d) ≫ B₂.quotient.p) F
      (Lie.targetMapLieHom Cv.iR F (B₂.embed Y)) = W₁.differential Y := by
  change Lie.targetMapLinear _ F (Lie.targetMapLinear Cv.iR F
    (Lie.targetMapLinear B₂.e.hom F Y)) = Lie.targetMapLinear (W₁.i ≫ W₁.π) F Y
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← LinearMap.comp_apply,
    ← Lie.targetMapLinear_comp, B₂.commutes]

variable (p : X₀.I → Space M₁.group) (hp : ∀ c, X₀.point c = B₂.embed (p c))

include hp in
theorem correction (z : H₁.integralSections) (c c' : X₀.I)
    (h : H₁.integralPointMap z • W₁.differential (p c) ∈
      orbit W₁.rationalImage (W₁.differential (p c'))) :
    ∃ a : rationalPoints Cv.leviSc, rationalPoints.map Cv.iR a •
      (B₂.quotient.motion z).φ (X₀.image c) = X₀.image c' := by
  obtain ⟨⟨_, b, rfl⟩, hb⟩ := h
  change rationalPoints.map (W₁.i ≫ W₁.π) b • W₁.differential (p c') = _ at hb
  rw [← W₁.differential_smul] at hb
  have he : (B₂.quotient.motion z).φ (X₀.image c) =
      Lie.targetMapLieHom Cv.iR F (B₂.embed (b • p c')) := by
    apply LiePinnedCover.injective_of_semisimple
      Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple B₂.isogeny
    rw [B₂.quotient.differential, B₂.compatibility, hb, CentralizerCover.Representatives.image, hp]
    exact congrArg (fun x => H₁.integralPointMap z • x) (B₂.compatibility (p c))
  refine ⟨(rationalPoints.map B₂.e.hom b)⁻¹, ?_⟩
  rw [he]
  change _ • Lie.targetMapLieHom Cv.iR F (Lie.targetMapLieHom B₂.e.hom F (b • p c')) = _
  rw [← LeviDescentActual.smul_targetMapLieHom, ← LeviDescentActual.smul_targetMapLieHom,
    map_inv, inv_smul_smul, CentralizerCover.Representatives.image, hp]
  rfl

variable {Z : A.CoverCells D} {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))} (N : W.Measures X₀ m)

include hp in
/-- An integral adjoint torus element moving one representative into
the orbit of another gives a change of variables on every face. -/
theorem transport [IsAffine N₁.group.X.left] (face : W₁.Face) (hm : MotionInvariant Z m)
    (g : N₁.integralPoints H₁) (c c' : X₀.I)
    (h : g.val • W₁.differential (p c) ∈ orbit W₁.rationalImage (W₁.differential (p c')))
    (t : A.faceIndices) : Nonempty ((W.rows X₀ t).row.TermTransport (N.row t) c c') := by
  obtain ⟨z, hz⟩ := g.property.1
  have htor : H₁.integralPointMap z ∈ (rationalPoints.map N₁.pin.inclusion).range :=
    hz.symm ▸ g.property.2
  have he := B₂.quotient.fixes z (B₂.lift face) _ A.V.centralizer htor
  obtain ⟨a, ha⟩ := B₂.correction p hp z c c' (by rw [hz]; exact h)
  exact ⟨(adjointRestriction B₂.quotient z he Z t).ofMotionInvariant N a ha hm⟩

end PinnedCoverAction
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
