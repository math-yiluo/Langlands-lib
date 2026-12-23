import Langlands.Endoscopy.Weighted.DiagramFaceRoots
import Langlands.Endoscopy.Weighted.DiagramFiniteShift
import Langlands.Endoscopy.Weighted.ShiftedPinnedChart
import Langlands.Endoscopy.Weighted.LiePinnedWeights

/-! # Pinned charts at finite matches on the elliptic face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard CentralProjection StableOrbit LieTorusTwist LocalDuality DiagramParameter
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

section Chamber

variable {F L K : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [CharZero K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {M : DiagramPinned F K} {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
  {x : Space M.group} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}

/-- In a rational chamber the character calculation of the splitting
    identifies its whole pinned action with the star action. -/
theorem LiePinnedSplitting.pin_star (Z : LiePinnedSplitting M U x T₀) (hM : M.RationalChamber)
    (τ : K ≃ₐ[F] K) : U.pin (galoisMap F L K τ) = (pinningStar M.pin τ).val := by
  rw [← hM τ]
  apply RootPairing.Equiv.weightHom_injective M.datum.datum
  exact LinearEquiv.ext fun χ => (Z.pin_weights τ χ).symm

end Chamber

namespace DiagramForwardEllipticFace

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [NormedField L] [Algebra F L] [CharZero L] [IsUltrametricDist L]
  [CompleteSpace L] [FiniteDimensional F L] [IsGalois F L]
  [Algebra L (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)]
  {m a h b g p r n : DiagramPinned F (SeparableClosure F)}
  {X : DiagramLieData m a h b g} {I : DiagramInnerData X p}
  (E : DiagramForwardEllipticFace I r)
  {S T₀ : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.toGrp.X.hom]
  {R : DiagramRootChart E.small.lattice L S}
  {t : DiagramTorusMatch R} {D : DiagramShiftData E.small n} {Y : m.lie}
  {U : LieTorusTwist r.datum (L ≃ₐ[F] L)} {x : r.lie}

/-- Use the single finite match for the shifted class and its Lie factor.
    The Levi root comparisons follow from the ambient root bijection. -/
def pinnedChart (full : Function.Surjective I.ambient)
    (A : t.FiniteShift D Y) (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
    (q : DiagramTransferRoots R) (fold : DiagramFolding E.small.lattice)
    (Z : LiePinnedSplitting r U x T₀) (B : DiagramMatchingTori R Z.coord)
    (V : E.small.diagram.PinnedTransport R)
    (based : X.T.θ.indexEquiv '' X.D.simple = X.D.simple)
    (parameter : ∀ σ i, i ∈ X.D.simple → q.s (orbitSum (D := X.D) X.T.θ i) =
      q.s ((V.ambient σ).coweightEquiv.symm (orbitSum (D := X.D) X.T.θ i))) :
    (A.shifted hx).PinnedChart T₀ where
  L := L
  S := S
  R := R
  m := t
  q := q
  fold := fold
  coroot := E.small_coroot full
  centralizer := E.small_centralizer full (Z.pin_star E.face.chamber) B
  U := U
  Z := Z
  V := V
  based := based
  parameter := parameter
  matching := B
  derived := rfl
  center := rfl

end DiagramForwardEllipticFace
end Langlands.Endoscopy.Weighted
