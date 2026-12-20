import Langlands.Endoscopy.Weighted.LiePinnedSplitting
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Galois transport in the geometric pinned coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open EquivariantCharacterValueDescent GeometricLie RationalLie StableOrbit MulAction
open LieTorusTwist LieLatticePoints Multiplicative
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {M : DiagramPinned F K}

/-- If the values at every geometric character in the pinning are the indicated
    lattice coordinates, transport of characters gives equivariance of points. -/
theorem DiagramPinned.torus_equivariant (M : DiagramPinned F K) {Λ : Type*} [AddCommGroup Λ]
    (ρ : Representation ℤ (L ≃ₐ[F] L) Λ) (u : M.datum.X →ₗ[ℤ] Λ)
    (hu : ∀ (τ : K ≃ₐ[F] K) χ, u (characterLattice.galoisRepresentation F K M.pin.torus τ χ) =
      ρ (galoisMap F L K τ) (u χ))
    (f : LieLatticePoints (galoisMap F L K) K ρ →* Points K M.group)
    (hf : ∀ a, ∃ t : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K,
      f a = Lie.affineBaseChangeEquiv F K M.group K (t ≫ M.pin.toSplitPinning.inclusion.hom.hom) ∧
      ∀ χ : M.datum.X, Lie.characterValue χ t = coords _ _ ρ a (ofAdd (u χ)))
    (τ : K ≃ₐ[F] K) (a : LieLatticePoints (galoisMap F L K) K ρ) :
    f (τ • a) = GaloisPoint.conjugate F K M.group τ (f a) := by
  obtain ⟨t, ht, hv⟩ := hf a
  obtain ⟨s, hs, hw⟩ := hf (τ • a)
  have e : s = inverseConjugate F K M.pin.torus τ⁻¹ t := by
    apply eq_of_characterValue_eq M.pin.isSplitTorus
    intro χ
    refine (hw χ).trans ?_
    rw [coords_smul, ← map_inv, ← hu]
    refine (congrArg (τ • ·) (hv (characterLattice.galoisRepresentation F K M.pin.torus τ⁻¹ χ))).symm.trans ?_
    exact Units.ext (characterValue_inverseConjugate F K M.pin.torus τ⁻¹ χ t).symm
  rw [hs, e, ht]
  refine (Lie.affineBaseChangeEquiv_target F K M.pin.inclusion
    (inverseConjugate F K M.pin.torus τ⁻¹ t)).trans ?_
  refine Eq.trans ?_ (congrArg (GaloisPoint.conjugate F K M.group τ)
    (Lie.affineBaseChangeEquiv_target F K M.pin.inclusion t)).symm
  refine (congrArg (fun v => v ≫ M.pin.inclusion.hom.hom)
    (affineBaseChangeEquiv_inverseConjugate F K M.pin.torus τ⁻¹ t)).trans ?_
  exact (DFunLike.congr_fun
    (GroupScheme.affinePointsTarget_naturality M.pin.torus.toGrp M.pin.inclusion
      (CommAlgCat.ofHom τ.toAlgHom))
    (Lie.affineBaseChangeEquiv F K M.pin.torus.toGrp K t)).symm

namespace LieTorusTwist.Coordinates

variable {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
  {X : Space M.group} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (Z : U.Coordinates T) (p : LieSplitting (Points K M.group) (extend K M.group X)
    (affinePoints T.toGrp (CommAlgCat.of F K)))

/-- The Galois action on the pinned points determines the action of the
    Springer representatives on the stabilizer. -/
theorem springer_of_pin_smul (hp : ∀ (τ : K ≃ₐ[F] K) a, Z.pin p (τ • a) = τ • Z.pin p a)
    (τ : K ≃ₐ[F] K) (a : LieLatticePoints (galoisMap F L K) K U.pinned.weights) :
    p.n τ * (Z.point p a).val * (p.n τ)⁻¹ =
      (Z.point p (U.correctPoint (galoisMap F L K τ) a)).val := by
  obtain ⟨b, rfl⟩ := MulAction.surjective τ a
  let δ := p.g⁻¹ * (τ • p.g)
  have hδ : p.n τ * δ ∈ isotropy (Points K M.group) (extend K M.group X) := by
    have h := (isotropy _ _).mul_mem ((isotropy _ _).inv_mem (p.r τ).property) (p.mem τ)
    rw [mul_assoc _ (p.n τ), inv_mul_cancel_left] at h
    exact h
  have hc : Commute (p.n τ * δ) ((τ • Z.point p b).val) := by
    have h : Commute (⟨p.n τ * δ, hδ⟩ : isotropy (Points K M.group) (extend K M.group X))
        (τ • Z.point p b) := by
      apply p.e.injective
      rw [map_mul, map_mul, mul_comm]
    exact congrArg Subtype.val h
  have he : (Z.point p (τ • b)).val = δ * (τ • Z.point p b).val * δ⁻¹ := by
    have h := hp τ b
    change p.g * (Z.point p (τ • b)).val * p.g⁻¹ = τ • (p.g * (Z.point p b).val * p.g⁻¹) at h
    rw [smul_mul', smul_mul', smul_inv'] at h
    change _ = δ * (τ • (Z.point p b).val) * δ⁻¹
    calc
      _ = p.g⁻¹ * (p.g * (Z.point p (τ • b)).val * p.g⁻¹) * p.g := by group
      _ = _ := by rw [h]; unfold δ; group
  rw [Z.point_correct, he, ← mul_assoc, ← mul_assoc, hc.eq]
  group

end LieTorusTwist.Coordinates

/-- Construct the comparison from the torus inclusion and its character values.
    The Springer action follows from the splitting relation. -/
def LiePinnedSplitting.ofPinned {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
    {X : Space M.group} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (Z : U.Coordinates T)
    (p : LieSplitting (Points K M.group) (extend K M.group X)
      (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hu : ∀ (τ : K ≃ₐ[F] K) χ, characterLattice.galoisRepresentation F K M.pin.torus τ χ =
      (U.pin (galoisMap F L K τ)).weightMap χ)
    (hp : ∀ a, ∃ t : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K,
      Z.pin p a = Lie.affineBaseChangeEquiv F K M.group K (t ≫ M.pin.toSplitPinning.inclusion.hom.hom) ∧
      ∀ χ : M.datum.X, Lie.characterValue χ t = coords _ _ U.pinned.weights a (ofAdd χ)) :
    LiePinnedSplitting M U X T where
  torus := hT
  coord := Z
  splitting := p
  springer := Z.springer_of_pin_smul p
    (M.torus_equivariant U.pinned.weights LinearMap.id hu (Z.pin p) hp)
  pinned := hp

end Langlands.Endoscopy.Weighted
