import Langlands.Endoscopy.Weighted.DiagramLieIntegral

/-! # Geometric lifts of integral ambient torus elements -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
open ConnectedCentreDatum EquivariantCharacterValueDescent LieLatticePoints Multiplicative

namespace LiePinnedLevi

variable {F K : Type} [Field F] [Field K] [Algebra F K] {M N : DiagramPinned F K}
    (V : LiePinnedLevi M N)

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

end LiePinnedLevi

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
  (V : LiePinnedLevi M N) {O : LocalField.TopologicalData F L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

theorem extend_torusConjugation (g : N.integralPoints H₀) (p : V.Lift g) (Y : Space M.group) :
    (extend K M.group (m.torusConjugation c q h J Z V I g Y)).val =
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

theorem torusConjugation_eq_iff (g : N.integralPoints H₀) (p : V.Lift g)
    (Y Y' : Space M.group) :
    m.torusConjugation c q h J Z V I g Y = Y' ↔
      M.includePoint p.s • (extend K M.group Y).val = (extend K M.group Y').val := by
  rw [← m.extend_torusConjugation c q h J Z V I g p Y]
  exact (Lie.lieKernelMapLinear_base_injective F K M.group).eq_iff.symm

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
