import Langlands.Endoscopy.Weighted.DiagramLieRamification
import Langlands.Endoscopy.Weighted.LiePinnedSplitting
import Langlands.Endoscopy.Weighted.DiagramTorusMatch

/-! # The matched Lie factor on the rational Lie algebra -/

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
  (m : DiagramTorusMatch R) (c : DiagramRootCover C)

/-- The point over the barred parameter in the geometric pinned coordinates. -/
def coverPoint : ToralPoint M.datum K :=
  (algebraMap L K).toAddMonoidHom.toIntLinearMap.comp
    (diagramToralPoint M.datum L (C.h.toLinearMap.baseChange L m.barred))

omit [IsScalarTower F L K] in
include c in
theorem coverPoint_regular : ToralRegular m.coverPoint := by
  intro i
  exact (map_ne_zero (algebraMap L K)).mpr (m.cover_regular c i)

variable [IsGalois F L] [IsSepClosure F K] [IsAlgClosed K]
  {U : LieTorusTwist M.datum (L ≃ₐ[F] L)} (q : DiagramTransferRoots R) (h : DiagramFolding C)
  (J : DiagramLieGalois R U q.s) {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (Z : LiePinnedSplitting M U X T₀)

/-- The Lie orbit factor with the Tate character of the restricted diagram parameter. -/
def pinnedOrbit : LieOrbitFactor (Points K M.group) (extend K M.group X)
    (affinePoints T₀.toGrp (CommAlgCat.of F K)) :=
  m.orbit q h Z.splitting (Z.coord.tate K Z.torus (J.kappa h m.ε m.roots)) c

omit [IsAlgClosed K] in
/-- The rational Lie factor at a chosen representative, evaluated with any
    geometric transporter from the base vector to that representative. -/
theorem rationalFactor_eq (Y : Space M.group) (a : Transporter (Points K M.group) (extend K M.group X))
    (ha : a.val • (extend K M.group X).val = (extend K M.group Y).val) :
    (m.pinnedOrbit c q h J Z).rationalFactor Y =
      q.lieDeltaII (C.lieImage m.barred) (m.fields q h) *
        (Z.coord.tate K Z.torus (J.kappa h m.ε m.roots)
          (lcClass (Z.splitting.atTransporter a) (Z.splitting.atTransporter_lc a)) : ℂ) := by
  rw [rationalFactor, ← ha]
  exact q.lieOrbit_value Z.splitting _ c m.barred (m.fields q h) (m.cover_regular c) a

omit [IsAlgClosed K] in
theorem rationalFactor_ne_zero (hX : X ∈ stableToralClass M.pin m.coverPoint) (Y : Space M.group) :
    (m.pinnedOrbit c q h J Z).rationalFactor Y ≠ 0 ↔ Y ∈ stableToralClass M.pin m.coverPoint := by
  rw [M.stableToralClass_eq m.coverPoint hX, rationalFactor, factor_ne_zero]
  exact ⟨fun hY => hY.1, fun hY => ⟨hY, (extend K M.group Y).property⟩⟩

/-- The chart uses the splitting which enters the Lie factor. -/
def pinnedChart := Z.chart (m.pinnedOrbit c q h J Z) rfl

variable [IsGalois F K] {Λ : Type*} [AddCommGroup Λ] (B₀ : LieAmbientRoots U Λ)
  (O : LocalField.TopologicalData F L)
  {G₀ : GroupScheme (Spec (CommRingCat.of F))} (H₀ : LocalFieldIntegralModel F G₀)
  {N : Type} [Finite N]
  (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H₀).group)
  (b : Module.Basis N ℤ Λ) (hi : IsClosedSubgroup i)
  (he : ∀ (τ : K ≃ₐ[F] K) a, incl O H₀ i B₀.action b K (τ • a) =
    GaloisPoint.conjugate F K G₀ τ (incl O H₀ i B₀.action b K a))

/-- Both directions of torus conjugation, with the multiplier for forward conjugation. -/
theorem rationalFactor_conjugation (g : integralTorus O H₀ i B₀.action b K) (Y : Space M.group) :
    let d := m.pinnedOrbit c q h J Z
    let A₀ := m.pinnedChart c q h J Z
    let e := conjugation M.pin.isConnectedReductive A₀ B₀ O H₀ i b hi he g
    let z := (character A₀ B₀ O H₀ i b hi he g : ℂ)
    d.rationalFactor (e Y) = z * d.rationalFactor Y ∧
    d.rationalFactor (e.symm Y) = z⁻¹ * d.rationalFactor Y := by
  exact ⟨factor_conjugation M.pin.isConnectedReductive _ B₀ O H₀ i b hi he g Y,
    factor_conjugation_inv M.pin.isConnectedReductive _ B₀ O H₀ i b hi he g Y⟩

variable [IsAffine G₀.X.left] (hf : HasDiagramFirstRoots C (R.point m.ε) q.s)
  (hpin : ∀ σ : inertia O F, U.pin σ.val = 1)
  (hu : ∀ (σ : inertia O F) y, B₀.action σ.val y = y)
  (hr : J.barredInertia O ≠ 1)

omit [IsGalois F K] in
include hf hpin hu hr in
/-- Ramification of the barred based root datum is detected on the integral torus. -/
theorem ramified_character : ∃ g, character (m.pinnedChart c q h J Z) B₀ O H₀ i b hi he g ≠ 1 := by
  obtain ⟨σ, hn⟩ := (J.barredInertia_ne_one_iff O).mp hr
  exact exists_ne_one (m.pinnedChart c q h J Z) B₀ O hpin (J.kappa h m.ε m.roots)
    hu H₀ i b hi he Z.torus rfl σ (J.obstruction h m.ε m.roots c hf σ.val hn)

include hf hpin hu hr in
/-- Weighted cancellation with the same point in the orbit factor and the weighted term. -/
theorem ramified_value_zero [IsAffine M.group.X.left] (hX : X ∈ stableToralClass M.pin m.coverPoint)
    (W : LieSumData F) (meas : W.Measures) (f : W.L → Space M.group)
    (p : LieOrbitRepresentatives (rationalPoints M.group) (stableToralClass M.pin m.coverPoint)
      (fun r => f (W.point r)))
    (change : ∀ g : integralTorus O H₀ i B₀.action b K, ∀ r s,
      conjugation M.pin.isConnectedReductive (m.pinnedChart c q h J Z) B₀ O H₀ i b hi he g
        (f (W.point r)) ∈ MulAction.orbit (rationalPoints M.group) (f (W.point s)) →
      Nonempty (W.TermTransport meas r s)) :
    W.value meas (fun r => (m.pinnedOrbit c q h J Z).rationalFactor (f (W.point r))) = 0 := by
  obtain ⟨g, hg⟩ := m.ramified_character c q h J Z B₀ O H₀ i b hi he hf hpin hu hr
  rw [M.stableToralClass_eq m.coverPoint hX] at p
  exact LieIntegralChart.value_zero M.pin.isConnectedReductive (m.pinnedChart c q h J Z)
    B₀ O H₀ i b hi he W meas f p change g hg

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
