import Langlands.Endoscopy.Weighted.LiePinnedCoordinates

/-! # Recovering the character action from the pinned splitting -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open EquivariantCharacterValueDescent GeometricLie RationalLie StableOrbit MulAction
open LieTorusTwist LieLatticePoints Multiplicative
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {M : DiagramPinned F K}

/-- The inclusion in geometric pinned coordinates. -/
def DiagramPinned.includePoint (N : DiagramPinned F K) :
    Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K →* Points K N.group :=
  (Lie.affineBaseChangeEquiv F K N.group K).toMonoidHom.comp
    (GroupScheme.affinePointsTarget N.pin.toSplitPinning.torus.toGrp
      N.pin.toSplitPinning.inclusion (CommAlgCat.of K K))

theorem DiagramPinned.includePoint_injective (N : DiagramPinned F K) :
    Function.Injective N.includePoint := by
  have : Mono N.pin.toSplitPinning.inclusion.hom.hom := N.pin.isMaximalTorus.2.1.mono_overHom
  intro x y h
  apply (cancel_mono N.pin.toSplitPinning.inclusion.hom.hom).mp
  exact (Lie.affineBaseChangeEquiv F K N.group K).injective h

theorem DiagramPinned.includePoint_inverseConjugate (N : DiagramPinned F K) (τ : K ≃ₐ[F] K)
    (t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K) :
    N.includePoint (inverseConjugate F K N.pin.torus τ⁻¹ t) = τ • N.includePoint t := by
  refine (Lie.affineBaseChangeEquiv_target F K N.pin.inclusion
    (inverseConjugate F K N.pin.torus τ⁻¹ t)).trans ?_
  refine Eq.trans ?_ (congrArg (GaloisPoint.conjugate F K N.group τ)
    (Lie.affineBaseChangeEquiv_target F K N.pin.inclusion t)).symm
  refine (congrArg (fun v => v ≫ N.pin.inclusion.hom.hom)
    (affineBaseChangeEquiv_inverseConjugate F K N.pin.torus τ⁻¹ t)).trans ?_
  exact (DFunLike.congr_fun
    (GroupScheme.affinePointsTarget_naturality N.pin.torus.toGrp N.pin.inclusion
      (CommAlgCat.ofHom τ.toAlgHom))
    (Lie.affineBaseChangeEquiv F K N.pin.torus.toGrp K t)).symm

private theorem power_injective [CharZero K] :
    Function.Injective fun n : ℤ => (Units.mk0 (2 : K) (by norm_num)) ^ n := by
  intro a b e
  apply (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
  apply Rat.cast_injective (α := K)
  simp only [Rat.cast_zpow, Rat.cast_ofNat]
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using congrArg Units.val e

private theorem separate [CharZero K] (ρ : Representation ℤ (L ≃ₐ[F] L) M.datum.X)
    (x y : M.datum.X) (h : ∀ a : LieLatticePoints (galoisMap F L K) K ρ,
      coords _ _ ρ a (ofAdd x) = coords _ _ ρ a (ofAdd y)) : x = y := by
  apply M.datum.datum.toPerfPair.injective
  apply LinearMap.ext
  intro z
  let b := M.datum.datum.flip.toLinearMap z
  let u := Units.mk0 (2 : K) (by norm_num)
  let a := (coords (galoisMap F L K) K ρ).symm
    (b.smulRight (Additive.ofMul u)).toAddMonoidHom.toMultiplicativeLeft
  exact power_injective (K := K) (h a)

namespace LiePinnedSplitting

variable {U : LieTorusTwist M.datum (L ≃ₐ[F] L)} {X : Space M.group}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (Z : LiePinnedSplitting M U X T)

include Z in
private theorem pin_action (τ : K ≃ₐ[F] K) (χ : M.datum.X)
    (a : LieLatticePoints (galoisMap F L K) K U.pinned.weights) :
    coords _ _ U.pinned.weights a
      (ofAdd (characterLattice.galoisRepresentation F K M.pin.torus τ⁻¹ χ)) =
    coords _ _ U.pinned.weights a (ofAdd (U.pinned.weights (galoisMap F L K τ)⁻¹ χ)) := by
  obtain ⟨t, ht, hv⟩ := Z.pinned a
  obtain ⟨s, hs, hw⟩ := Z.pinned (τ • a)
  have e : s = inverseConjugate F K M.pin.torus τ⁻¹ t := by
    apply M.includePoint_injective
    rw [M.includePoint_inverseConjugate]
    exact hs.symm.trans ((Z.coord.pin_smul Z.splitting Z.springer τ a).trans
      (congrArg (τ • ·) ht))
  apply MulAction.injective τ
  refine Eq.trans ?_ ((hw χ).trans (coords_smul _ _ _ τ a χ))
  rw [e]
  refine (congrArg (τ • ·) (hv (characterLattice.galoisRepresentation F K M.pin.torus τ⁻¹ χ))).symm.trans ?_
  exact Units.ext (characterValue_inverseConjugate F K M.pin.torus τ⁻¹ χ t).symm

include Z in
/-- The pinned action in the splitting is the actual character action. -/
theorem pin_weights [CharZero K] (τ : K ≃ₐ[F] K) (χ : M.datum.X) :
    characterLattice.galoisRepresentation F K M.pin.torus τ χ =
      (U.pin (galoisMap F L K τ)).weightMap χ := by
  apply separate (K := K) (M := M) U.pinned.weights
  intro a
  have e := Z.pin_action τ⁻¹ χ a
  rw [inv_inv, map_inv (galoisMap F L K) τ, inv_inv] at e
  exact e

end LiePinnedSplitting
end Langlands.Endoscopy.Weighted
