import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieCancellation
import Langlands.Endoscopy.Weighted.LiePinnedPoints
import Langlands.Endoscopy.Weighted.LieRationalRow

/-! # The integral torus character for a covering Levi -/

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
  (V : LiePinnedLevi M N) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

/-- The character of the rational ambient torus intersected with the integral model. -/
def leviTorusCharacter : N.integralPoints H₀ →* ℂˣ :=
  (character (m.leviPinnedChart c q h J Z) (I.roots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant).comp I.fromPinned.toMonoidHom

/-- Action of an integral ambient torus point on the rational Lie algebra of the cover. -/
def leviTorusConjugation (g : N.integralPoints H₀) : Space M.group ≃ₗ⁅F⁆ Space M.group :=
  conjugation M.pin.isConnectedReductive (m.leviPinnedChart c q h J Z) (I.roots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g)

theorem leviTorusConjugation_mul (g k : N.integralPoints H₀) (Y : Space M.group) :
    m.leviTorusConjugation c q h J Z V I (g * k) Y =
      m.leviTorusConjugation c q h J Z V I g (m.leviTorusConjugation c q h J Z V I k Y) := by
  unfold leviTorusConjugation
  rw [map_mul]
  exact conjugation_mul _ _ _ _ _ _ _ _ _ _ _ _

/-- The forward and inverse transformation formulas use a single character. -/
theorem torus_transformation_of_levi (g : N.integralPoints H₀) (Y : Space M.group) :
    let d := m.leviPinnedOrbit c q h J Z
    let e := m.leviTorusConjugation c q h J Z V I g
    let z := (m.leviTorusCharacter c q h J Z V I g : ℂ)
    d.rationalFactor (e Y) = z * d.rationalFactor Y ∧
    d.rationalFactor (e.symm Y) = z⁻¹ * d.rationalFactor Y :=
  m.rationalFactor_conjugation_of_levi c q h J Z (I.roots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g) Y

variable (hf : HasDiagramFirstRoots C (R.point m.ε) q.s) (hr : J.barredInertia O ≠ 1)

include hf hr in
/-- The multiplier is nontrivial on the integral rational torus for ramified barred data. -/
theorem leviTorusCharacter_ne_one : m.leviTorusCharacter c q h J Z V I ≠ 1 := by
  obtain ⟨g, hg⟩ := m.ramified_character_of_levi c q h J Z (I.roots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant hf (I.pin_unramified V Z.pin_weights) I.unramified hr
  obtain ⟨g, rfl⟩ := I.fromPinned.surjective g
  intro e
  exact hg (DFunLike.congr_fun e g)

include hf hr in
/-- A single integral point acts with a nonidentity scalar on the entire factor. -/
theorem exists_torus_multiplier_of_levi : ∃ g : N.integralPoints H₀,
    m.leviTorusCharacter c q h J Z V I g ≠ 1 ∧ ∀ Y : Space M.group,
      (m.leviPinnedOrbit c q h J Z).rationalFactor (m.leviTorusConjugation c q h J Z V I g Y) =
      (m.leviTorusCharacter c q h J Z V I g : ℂ) * (m.leviPinnedOrbit c q h J Z).rationalFactor Y := by
  have hne := m.leviTorusCharacter_ne_one c q h J Z V I hf hr
  obtain ⟨g, hg⟩ : ∃ g, m.leviTorusCharacter c q h J Z V I g ≠ 1 := by
    by_contra! h₁
    exact hne (MonoidHom.ext h₁)
  exact ⟨g, hg, fun Y => (m.torus_transformation_of_levi c q h J Z V I g Y).1⟩

include hf hr in
/-- Weighted descent row with the same argument for the Lie factor and the integral. -/
theorem torus_row_cancels_of_levi [IsAffine M.group.X.left] (hX : X ∈ stableToralClass M.pin m.coverPoint)
    (W : LieSumData F) (meas : W.Measures) (f : W.L → Space M.group) (a : ℂ)
    (p : LieOrbitRepresentatives (rationalPoints M.group) (stableToralClass M.pin m.coverPoint)
      (fun r => f (W.point r)))
    (change : ∀ g : N.integralPoints H₀, ∀ r s,
      m.leviTorusConjugation c q h J Z V I g (f (W.point r)) ∈
        MulAction.orbit (rationalPoints M.group) (f (W.point s)) →
      Nonempty (W.TermTransport meas r s)) :
    ((m.leviPinnedOrbit c q h J Z).row W meas f a).Cancels := by
  obtain ⟨g, hg, _⟩ := m.exists_torus_multiplier_of_levi c q h J Z V I hf hr
  rw [M.stableToralClass_eq m.coverPoint hX] at p
  exact row_cancels M.pin.isConnectedReductive (m.leviPinnedChart c q h J Z) (I.roots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant W meas f a p (I.fromPinned g) hg (change g)

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
