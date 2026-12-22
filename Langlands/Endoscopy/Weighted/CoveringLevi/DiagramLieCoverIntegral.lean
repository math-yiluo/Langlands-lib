import Langlands.Endoscopy.Weighted.DiagramLieCoverIntegral
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieCancellation

/-! # The integral torus action on a pinned covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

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
  (V : LiePinnedCoverLevi M N) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

/-- The character of the rational ambient torus intersected with the integral model. -/
def leviCoverTorusCharacter : N.integralPoints H₀ →* ℂˣ :=
  (character (m.leviPinnedChart c q h J Z) (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant).comp I.fromPinned.toMonoidHom

/-- Action of an integral ambient torus point on the rational Lie algebra of the cover. -/
def leviCoverTorusConjugation (g : N.integralPoints H₀) : Space M.group ≃ₗ⁅F⁆ Space M.group :=
  conjugation M.pin.isConnectedReductive (m.leviPinnedChart c q h J Z) (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g)

/-- The forward and inverse transformation formulas use a single character. -/
theorem cover_torus_transformation_of_levi (g : N.integralPoints H₀) (Y : Space M.group) :
    let d := m.leviPinnedOrbit c q h J Z
    let e := m.leviCoverTorusConjugation c q h J Z V I g
    let z := (m.leviCoverTorusCharacter c q h J Z V I g : ℂ)
    d.rationalFactor (e Y) = z * d.rationalFactor Y ∧
    d.rationalFactor (e.symm Y) = z⁻¹ * d.rationalFactor Y :=
  m.rationalFactor_conjugation_of_levi c q h J Z (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g) Y

variable (hf : HasDiagramFirstRoots C (R.point m.ε) q.s) (hr : J.barredInertia O ≠ 1)

include hf hr in
/-- The multiplier is nontrivial on the integral rational torus for ramified barred data. -/
theorem leviCoverTorusCharacter_ne_one : m.leviCoverTorusCharacter c q h J Z V I ≠ 1 := by
  obtain ⟨g, hg⟩ := m.ramified_character_of_levi c q h J Z (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant hf (I.cover_pin_unramified V Z.pin_weights) I.unramified hr
  obtain ⟨g, rfl⟩ := I.fromPinned.surjective g
  intro e
  exact hg (DFunLike.congr_fun e g)

include hf hr in
/-- A single integral point acts with a nonidentity scalar on the entire factor. -/
theorem exists_cover_torus_multiplier_of_levi : ∃ g : N.integralPoints H₀,
    m.leviCoverTorusCharacter c q h J Z V I g ≠ 1 ∧ ∀ Y : Space M.group,
      (m.leviPinnedOrbit c q h J Z).rationalFactor (m.leviCoverTorusConjugation c q h J Z V I g Y) =
      (m.leviCoverTorusCharacter c q h J Z V I g : ℂ) * (m.leviPinnedOrbit c q h J Z).rationalFactor Y := by
  have hne := m.leviCoverTorusCharacter_ne_one c q h J Z V I hf hr
  obtain ⟨g, hg⟩ : ∃ g, m.leviCoverTorusCharacter c q h J Z V I g ≠ 1 := by
    by_contra! h₁
    exact hne (MonoidHom.ext h₁)
  exact ⟨g, hg, fun Y => (m.cover_torus_transformation_of_levi c q h J Z V I g Y).1⟩

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted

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
  (V : LiePinnedCoverLevi M N) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

theorem extend_leviCoverTorusConjugation (g : N.integralPoints H₀) (p : V.Lift g) (Y : Space M.group) :
    (extend K M.group (m.leviCoverTorusConjugation c q h J Z V I g Y)).val =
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
  apply extend_conjugation M.pin.isConnectedReductive A₀ (I.coverRoots V Z.pin_weights)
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

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
