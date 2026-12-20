import Langlands.Endoscopy.Weighted.LiePinnedCoverLevi
import Langlands.Endoscopy.Weighted.DiagramLieCancellation
import Langlands.Endoscopy.Weighted.LiePinnedPoints
import Langlands.Endoscopy.Weighted.LieRationalRow

/-! # The integral torus action for a pinned Levi in a cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open StarActionFiniteStage LieTorusTwist LieLatticePoints Multiplicative LieIntegralChart
open Ramification.Local Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {F L K : Type} [Field F] [Field L] [Algebra F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (O : LocalField.TopologicalData F L) (N : DiagramPinned F K)
  (H : LocalFieldIntegralModel F N.group)

namespace LiePinnedIntegral

variable {N H O} (B : LiePinnedIntegral O N H)

variable [IsGalois F L] [IsGalois F K]

variable {M : DiagramPinned F K} (P : LiePinnedCoverLevi M N)
  {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
  (hu : ∀ (τ : K ≃ₐ[F] K) χ, characterLattice.galoisRepresentation F K M.pin.torus τ χ =
    (U.pin (galoisMap F L K τ)).weightMap χ)

/-- Use the ambient geometric characters for the integral chart of the Levi. -/
def coverRoots : LieAmbientRoots U N.datum.X := P.ambientRoots B.split_L hu

include B P hu in
theorem cover_pin_unramified (σ : inertia O F) : U.pin σ.val = 1 :=
  P.pin_eq_one B.split_L hu σ.val (B.unramified σ)

end LiePinnedIntegral
end Langlands.Endoscopy.Weighted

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
variable [IsGalois F L] [IsSepClosure F K] [IsAlgClosed K]
  {U : LieTorusTwist M.datum (L ≃ₐ[F] L)} (q : DiagramTransferRoots R) (h : DiagramFolding C)
  (J : DiagramLieGalois R U q.s) {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (Z : LiePinnedSplitting M U X T₀)
  [IsGalois F K] [CharZero K] {N : DiagramPinned F K} [IsAffine N.group.X.left]
  (V : LiePinnedCoverLevi M N) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

/-- The character of the rational ambient torus intersected with the integral model. -/
def coverTorusCharacter : N.integralPoints H₀ →* ℂˣ :=
  (character (m.pinnedChart c q h J Z) (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant).comp I.fromPinned.toMonoidHom

/-- Action of an integral ambient torus point on the rational Lie algebra of the cover. -/
def coverTorusConjugation (g : N.integralPoints H₀) : Space M.group ≃ₗ⁅F⁆ Space M.group :=
  conjugation M.pin.isConnectedReductive (m.pinnedChart c q h J Z) (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g)

/-- The forward and inverse transformation formulas use a single character. -/
theorem cover_torus_transformation (g : N.integralPoints H₀) (Y : Space M.group) :
    let d := m.pinnedOrbit c q h J Z
    let e := m.coverTorusConjugation c q h J Z V I g
    let z := (m.coverTorusCharacter c q h J Z V I g : ℂ)
    d.rationalFactor (e Y) = z * d.rationalFactor Y ∧
    d.rationalFactor (e.symm Y) = z⁻¹ * d.rationalFactor Y :=
  m.rationalFactor_conjugation c q h J Z (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g) Y

variable (hf : HasDiagramFirstRoots C (R.point m.ε) q.s) (hr : J.barredInertia O ≠ 1)

include hf hr in
/-- The multiplier is nontrivial on the integral rational torus for ramified barred data. -/
theorem coverTorusCharacter_ne_one : m.coverTorusCharacter c q h J Z V I ≠ 1 := by
  obtain ⟨g, hg⟩ := m.ramified_character c q h J Z (I.coverRoots V Z.pin_weights)
    O H₀ I.torus I.basis I.closed I.equivariant hf (I.cover_pin_unramified V Z.pin_weights) I.unramified hr
  obtain ⟨g, rfl⟩ := I.fromPinned.surjective g
  intro e
  exact hg (DFunLike.congr_fun e g)

include hf hr in
/-- A single integral point acts with a nonidentity scalar on the entire factor. -/
theorem exists_cover_torus_multiplier : ∃ g : N.integralPoints H₀,
    m.coverTorusCharacter c q h J Z V I g ≠ 1 ∧ ∀ Y : Space M.group,
      (m.pinnedOrbit c q h J Z).rationalFactor (m.coverTorusConjugation c q h J Z V I g Y) =
      (m.coverTorusCharacter c q h J Z V I g : ℂ) * (m.pinnedOrbit c q h J Z).rationalFactor Y := by
  have hne := m.coverTorusCharacter_ne_one c q h J Z V I hf hr
  obtain ⟨g, hg⟩ : ∃ g, m.coverTorusCharacter c q h J Z V I g ≠ 1 := by
    by_contra! h₁
    exact hne (MonoidHom.ext h₁)
  exact ⟨g, hg, fun Y => (m.cover_torus_transformation c q h J Z V I g Y).1⟩

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
open ConnectedCentreDatum EquivariantCharacterValueDescent LieLatticePoints Multiplicative

namespace LiePinnedCoverLevi

variable {F K : Type} [Field F] [Field K] [Algebra F K] {M N : DiagramPinned F K}
    (V : LiePinnedCoverLevi M N)

theorem exists_root_lift [IsAlgClosed K]
    (t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K) :
    ∃ s : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K, ∀ α : Q M.datum,
      Lie.characterValue α.val s = Lie.characterValue (V.inclusion α) t := by
  let i := (Q M.datum).subtype.toAddMonoidHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  let f := (N.values t).comp V.inclusion.toAddMonoidHom.toMultiplicative
  obtain ⟨ψ, hψ⟩ := ((Ngo.Local.imageDual i).2.2 K f).mp (by
    intro x hx
    rw [(map_eq_zero_iff i hi).mp hx, ofAdd_zero, map_one])
  obtain ⟨s, hs⟩ := exists_characterValue_eq M.pin.isSplitTorus ψ.toAdditiveRight
  exact ⟨s, fun α => (hs α.val).trans (DFunLike.congr_fun hψ (ofAdd α))⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H₀ : LocalFieldIntegralModel F N.group}

/-- A geometric lift need only match the ambient point on the Levi roots. -/
structure Lift (g : N.integralPoints H₀) where
  t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K
  ht : N.includePoint t = GaloisPoint.extend F K N.group (rationalCoeffEquiv F N.group g.val)
  s : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K
  hs : ∀ α : Q M.datum, Lie.characterValue α.val s = Lie.characterValue (V.inclusion α) t

theorem lift_nonempty [IsGalois F K] [IsAffine N.group.X.left] [IsAlgClosed K]
    (g : N.integralPoints H₀) : Nonempty (V.Lift g) := by
  obtain ⟨t, ht⟩ := (N.mem_range_includePoint g.val).mpr g.property.2
  obtain ⟨s, hs⟩ := V.exists_root_lift t
  exact ⟨⟨t, ht, s, hs⟩⟩

end LiePinnedCoverLevi

namespace DiagramTorusMatch

variable {F L K : Type} [Field F] [NormedField L] [Algebra F L] [Field K] [Algebra F K]
  [Algebra L K] [IsScalarTower F L K]
  {D D' A B H G : BasedDatum.{0,0,0}} {M : DiagramPinned F K}
  {T : DiagramTorusMaps D D' M.datum A B} {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C L S}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L]
  (m : DiagramTorusMatch R) (c : DiagramRootCover C)
variable [IsGalois F L] [IsSepClosure F K] [IsAlgClosed K]
  {U : LieTorusTwist M.datum (L ≃ₐ[F] L)} (q : DiagramTransferRoots R) (h : DiagramFolding C)
  (J : DiagramLieGalois R U q.s) {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (Z : LiePinnedSplitting M U X T₀)
  [IsGalois F K] [CharZero K] {N : DiagramPinned F K} [IsAffine N.group.X.left]
  (V : LiePinnedCoverLevi M N) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

theorem extend_coverTorusConjugation (g : N.integralPoints H₀) (p : V.Lift g) (Y : Space M.group) :
    (extend K M.group (m.coverTorusConjugation c q h J Z V I g Y)).val =
      M.includePoint p.s • (extend K M.group Y).val := by
  let A₀ := m.pinnedChart c q h J Z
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
