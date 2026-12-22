import Langlands.Endoscopy.Weighted.DiagramLieAmbient
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieCoverIntegral

/-! # Ambient conjugation on the Lie algebra of a covering Levi -/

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
  (V : LiePinnedCover M N) (B₀ : V.Face) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

include B₀ in
/-- The action on the covering Lie algebra is the restriction of ambient conjugation. -/
theorem differential_leviTorusConjugation (g : N.integralPoints H₀) (Y : Space M.group) :
    V.differential (m.leviCoverTorusConjugation c q h J Z V.levi I g Y) = g.val • V.differential Y := by
  obtain ⟨p⟩ := V.levi.lift_nonempty g
  apply Lie.lieKernelMapLinear_base_injective F K N.group
  change (extend K N.group (V.differential _)).val =
    (extend K N.group (g.val • V.differential Y)).val
  rw [extend_smul]
  have nat (Y' : Space M.group) : (extend K N.group (V.differential Y')).val =
      Lie.targetMapLinear B₀.realization.f K (extend K M.group Y').val :=
    lieKernelMapLinear_targetMapLinear (V.i ≫ V.π) (Algebra.ofId F K) Y'
  rw [nat, nat, m.extend_leviCoverTorusConjugation c q h J Z V.levi I g p Y,
    B₀.realization.map_action p, p.ht]
  rfl

include B₀ in
theorem ambient_conjugation_iff_of_levi (g : N.integralPoints H₀) (Y Y' : Space M.group) :
    g.val • V.differential Y = V.differential Y' ↔
    m.leviCoverTorusConjugation c q h J Z V.levi I g Y = Y' := by
  rw [← m.differential_leviTorusConjugation c q h J Z V B₀ I, V.differential_injective.eq_iff]

include B₀ in
/-- The ambient conjugation relation suffices to compare the factors in both directions. -/
theorem ambient_transformation_of_levi (g : N.integralPoints H₀) (Y Y' : Space M.group)
    (he : g.val • V.differential Y = V.differential Y') :
    let d := m.leviPinnedOrbit c q h J Z
    let z := (m.leviCoverTorusCharacter c q h J Z V.levi I g : ℂ)
    d.rationalFactor Y' = z * d.rationalFactor Y ∧
    d.rationalFactor Y = z⁻¹ * d.rationalFactor Y' := by
  have h₁ := (m.cover_torus_transformation_of_levi c q h J Z V.levi I g Y).1
  have h₂ := (m.cover_torus_transformation_of_levi c q h J Z V.levi I g
    (m.leviCoverTorusConjugation c q h J Z V.levi I g Y)).2
  have e := (m.ambient_conjugation_iff_of_levi c q h J Z V B₀ I g Y Y').mp he
  rw [e] at h₁
  rw [LieEquiv.symm_apply_apply, e] at h₂
  exact ⟨h₁, h₂⟩

include B₀ in
/-- One integral ambient conjugator works for every rational Lie vector. -/
theorem exists_ambient_multiplier_of_levi (hf : HasDiagramFirstRoots C (R.point m.ε) q.s)
    (hr : J.barredInertia O ≠ 1) :
    ∃ g : N.integralPoints H₀, m.leviCoverTorusCharacter c q h J Z V.levi I g ≠ 1 ∧
      ∀ Y : Space M.group, ∃! Y' : Space M.group,
        g.val • V.differential Y = V.differential Y' ∧
        (m.leviPinnedOrbit c q h J Z).rationalFactor Y' =
          (m.leviCoverTorusCharacter c q h J Z V.levi I g : ℂ) * (m.leviPinnedOrbit c q h J Z).rationalFactor Y := by
  obtain ⟨g, hg, ht⟩ := m.exists_cover_torus_multiplier_of_levi c q h J Z V.levi I hf hr
  refine ⟨g, hg, fun Y => ⟨_, ⟨(m.differential_leviTorusConjugation c q h J Z V B₀ I g Y).symm,
    ht Y⟩, ?_⟩⟩
  intro Y' hY'
  exact ((m.ambient_conjugation_iff_of_levi c q h J Z V B₀ I g Y Y').mp hY'.1).symm

include B₀ in
/-- Transport is needed only for pairs related by the detecting element up to the
    image of rational points of the covering subgroup. -/
theorem ambient_row_cancels_of_levi [IsAffine M.group.X.left] (hX : X ∈ stableToralClass M.pin m.coverPoint)
    (W : LieSumData F) (meas : W.Measures) (f : W.L → Space M.group) (a : ℂ)
    (p : LieOrbitRepresentatives (rationalPoints M.group) (stableToralClass M.pin m.coverPoint)
      (fun r => f (W.point r)))
    (g : N.integralPoints H₀) (hg : m.leviCoverTorusCharacter c q h J Z V.levi I g ≠ 1)
    (change : ∀ r s, g.val • V.differential (f (W.point r)) ∈
        MulAction.orbit V.rationalImage (V.differential (f (W.point s))) →
      Nonempty (W.TermTransport meas r s)) :
    ((m.leviPinnedOrbit c q h J Z).row W meas f a).Cancels := by
  rw [M.stableToralClass_eq m.coverPoint hX] at p
  refine row_cancels M.pin.isConnectedReductive (m.leviPinnedChart c q h J Z)
    (I.coverRoots V.levi Z.pin_weights) O H₀ I.torus I.basis I.closed I.equivariant
    W meas f a p (I.fromPinned g) hg ?_
  intro r s hrs
  apply change r s
  rw [← m.differential_leviTorusConjugation c q h J Z V B₀ I, V.differential_mem_orbit_iff]
  exact hrs

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
