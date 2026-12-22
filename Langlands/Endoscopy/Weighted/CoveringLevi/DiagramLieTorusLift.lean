import Langlands.Endoscopy.Weighted.DiagramLieTorusLift
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieIntegral

/-! # Geometric lifts of the integral torus action on a covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
open ConnectedCentreDatum EquivariantCharacterValueDescent LieLatticePoints Multiplicative

namespace DiagramTorusMatch

variable {F L K : Type} [Field F] [NormedField L] [Algebra F L] [Field K] [Algebra F K]
  [Algebra L K] [IsScalarTower F L K]
  {D D' A B H G : BasedDatum.{0,0,0}} {M : DiagramPinned F K}
  {T : DiagramTorusMaps D D' M.datum A B} {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C L S}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L]
  (m : DiagramTorusMatch R) (c : DiagramLeviRoots R)
variable [IsGalois F L] [IsSepClosure F K] [IsAlgClosed K]
  {U : LieTorusTwist M.datum (L ≃ₐ[F] L)} (q : DiagramTransferRoots R) (h : DiagramFolding C)
  (J : DiagramLieGalois R U q.s) {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (Z : LiePinnedSplitting M U X T₀)
  [IsGalois F K] [CharZero K] {N : DiagramPinned F K} [IsAffine N.group.X.left]
  (V : LiePinnedLevi M N) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

theorem extend_leviTorusConjugation (g : N.integralPoints H₀) (p : V.Lift g) (Y : Space M.group) :
    (extend K M.group (m.leviTorusConjugation c q h J Z V I g Y)).val =
      M.includePoint p.s • (extend K M.group Y).val := by
  let A₀ := m.leviPinnedChart c q h J Z
  let a := (coords (galoisMap F L K) K U.pinned.weights).symm (M.values p.s)
  have ha : coords _ _ U.pinned.weights a = M.values p.s := MulEquiv.apply_symm_apply _ _
  have hp : A₀.pin a = M.includePoint p.s := by
    obtain ⟨s, hpin, hs⟩ := Z.pinned a
    have e : s = p.s := by
      apply eq_of_characterValue_eq M.pin.isSplitTorus
      intro χ
      exact (hs χ).trans (DFunLike.congr_fun ha (ofAdd χ))
    subst s
    exact hpin
  apply extend_conjugation M.pin.isConnectedReductive A₀ (I.roots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g) (M.includePoint p.s) _ Y
  refine (congrArg (A₀.projectRoots (N.twist I.split_L).weights V.inclusion)
    (I.coordinates_eq g p.t p.ht)).trans ?_
  rw [← hp, ← A₀.adjointTorus_roots]
  change A₀.adjointTorus ((coords _ _ (N.twist I.split_L).weights (I.point p.t)).comp
    V.inclusion.toAddMonoidHom.toMultiplicative) = _
  apply congrArg A₀.adjointTorus
  rw [LiePinnedIntegral.point, MulEquiv.apply_symm_apply]
  apply MonoidHom.ext
  intro α
  change N.values p.t (ofAdd (V.inclusion α.toAdd)) =
    coords _ _ U.pinned.weights a (ofAdd α.toAdd.val)
  rw [ha]
  exact (p.hs α.toAdd).symm

theorem leviTorusConjugation_eq_iff (g : N.integralPoints H₀) (p : V.Lift g)
    (Y Y' : Space M.group) :
    m.leviTorusConjugation c q h J Z V I g Y = Y' ↔
      M.includePoint p.s • (extend K M.group Y).val = (extend K M.group Y').val := by
  rw [← m.extend_leviTorusConjugation c q h J Z V I g p Y]
  exact (Lie.lieKernelMapLinear_base_injective F K M.group).eq_iff.symm

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
