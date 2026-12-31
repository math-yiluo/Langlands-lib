import Langlands.Endoscopy.Weighted.PinnedFrameCoverDomain
import Langlands.Endoscopy.Weighted.FrameLevelCover

/-! # From a model on the prescribed cover to a pinned square -/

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
  {R : K.Descent i} (H : R.Covers)

namespace Attached
variable {S : Common K.realization i} (U₁ : K.pairs.Restriction i.val S.source)
  {b : Fin (Nat.card {k // K.pairs.survives k})} (N : Attached S (S.z b))

/-- The chosen integral maximal torus lies in the smaller Levi of this twist. -/
def Fits : Prop := SubgroupFunctor.range N.models.model.t ≤ SubgroupFunctor.range (U₁.f ≫ N.large)

theorem level_iff (B : FrameLeviCover (U₁.f ≫ N.large)) :
    Nonempty (B.Level N.models.model) ↔ N.Fits U₁ := by
  rw [B.level_iff]
  refine and_iff_right ⟨S.lowerMap U₁ (S.z b), ?_⟩
  simp only [Common.lowerMap, large, Category.assoc, N.models.square]

variable {G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₀.X.hom]
  {f₀ : U₁.H ⟶ G₀} (A₀ : U₁.Refinement f₀)

/-- A pinned realization of the projection of the common covering Levi
and its shifted base vector, independent of the ambient cover. -/
structure PinnedShift where
  M : DiagramPinned F (SeparableClosure F)
  top : A₀.cover.P ≅ M.group
  u : Space M.group
  lift : Lie.targetMapLinear top.hom F A₀.lift.w = u
  shift : ShiftedClass M u
  e : U₁.H ≅ shift.n.group
  base : Lie.targetMapLinear e.hom F U₁.x = shift.basePoint
  proj : A₀.cover.f ≫ e.hom = top.hom ≫ shift.D.f

namespace CoverSquare
variable {U₁ N A₀} (B : CoverSquare U₁ N A₀)

def pinnedShift : PinnedShift U₁ A₀ := ⟨B.M, B.top, B.u, B.lift, B.shift, B.e, B.base, B.proj⟩

include B in
theorem fits : N.Fits U₁ := by
  unfold Fits
  rw [← B.L₁.torus, ← B.square]
  have he := SubgroupFunctor.range_iso_comp (B.e ≪≫ B.low) (B.L₁.l ≫ B.L₁.p)
  rw [Iso.trans_hom, Category.assoc] at he
  rw [he]
  exact SubgroupFunctor.range_comp_le _ _

end CoverSquare

namespace PinnedShift
variable {U₁ A₀ N} (Z : PinnedShift U₁ A₀)

theorem inverse_projection : Z.top.inv ≫ A₀.cover.f = Z.shift.D.f ≫ Z.e.inv := by
  rw [← cancel_mono Z.e.hom, Category.assoc, Z.proj, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

variable (Y : A₀.lift.Realization (U₁.f ≫ N.large)) (L₀ : Y.cover.Level N.models.model)
  {H₂ : DiagramPinned F (SeparableClosure F)} (V₀ : LiePinnedCover Z.M H₂)
  (J₀ : LocalFieldIntegralModel F H₂.group) (q : CoverLieMotion.CommonAdjoint L₀.hom J₀)
  (h : Z.top.inv ≫ Y.j ≫ (Y.cover.π ≫ Y.cover.d) ≫ q.p = V₀.i ≫ V₀.π)

include h in
/-- The projection is the original map of the frame. Its inverse change
of coordinates gives the lower arrow and the square of the pinned action. -/
def square : CoverSquare U₁ N A₀ where
  L₁ := L₀.levi
  Cv := L₀.cover
  torus := L₀.torusModel
  M := Z.M
  H₂ := H₂
  affM := isAffine_of_isAffineHom Z.M.group.X.hom
  affH := isAffine_of_isAffineHom H₂.group.X.hom
  top := Z.top
  u := Z.u
  lift := Z.lift
  shift := Z.shift
  pinned := V₀
  level := J₀
  action := ⟨Z.top.symm, q, h⟩
  low := Z.e.symm
  cover := Z.inverse_projection
  e := Z.e
  base := Z.base
  square := by
    change Z.e.hom ≫ Z.e.inv ≫ L₀.l ≫ L₀.p = _
    rw [Iso.hom_inv_id_assoc, L₀.face]
  proj := Z.proj

end PinnedShift
end Attached
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
