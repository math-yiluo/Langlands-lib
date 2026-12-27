import Langlands.Endoscopy.Weighted.LieGeometricCoordinates
import Langlands.Endoscopy.Weighted.ScalarCocharacterPoints
import Langlands.Endoscopy.Weighted.ToralConjugationProof

/-! # Evaluation of Lie factor coordinates by torus conjugation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open LieTorusTwist TorusPointsTensorGalois GeometricLie RationalLie StableOrbit
open LieLatticePoints Multiplicative Nonstandard
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F K L : Type} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [Field L] [Algebra F L] [IsGalois F L] [Algebra L K] [IsScalarTower F L K]

namespace LieTorusTwist

private theorem tensor_value (χ : characterLattice (baseChanged F K T))
    (z : Additive Kˣ) (ν : cocharacterLattice (baseChanged F K T)) :
    Lie.characterValue χ ((Lie.affineBaseChangeEquiv F K T.toGrp K).symm
      (coefficientEvaluation F K T (z ⊗ₜ[ULift.{0} ℤ] ν)).toMul) =
        z.toMul ^ latticePairing _ χ ν := by
  have h : (coefficientEvaluation F K T (z ⊗ₜ[ULift.{0} ℤ] ν)).toMul =
      ScalarPoints.atUnit F K T ν z.toMul := (ScalarPoints.atUnit_tensor ν z.toMul).symm
  rw [h, ScalarPoints.atUnit_apply, MulEquiv.symm_apply_apply]
  erw [CoordinateWeights.characterValue_cocharacter]
  change Gm.algebraPointsEquiv K ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm
    z.toMul) ^ _ = _
  rw [MulEquiv.apply_symm_apply]

variable {D : BasedDatum.{0,0,0}} (U : LieTorusTwist D (L ≃ₐ[F] L))
  (hK : IsSplitTorus (baseChanged F K T).toGrp)
  (e : D.Y ≃+ cocharacterLattice (baseChanged F K T))

/-- A character paired with the geometric cocharacters according to the
root datum reads the corresponding lattice coordinate at every point. -/
theorem chart_value (χ : characterLattice (baseChanged F K T)) (ξ : D.X)
    (he : ∀ y, latticePairing _ χ (e y) = D.datum.toLinearMap ξ y)
    (v : affinePoints T.toGrp (CommAlgCat.of F K)) :
    Lie.characterValue χ ((Lie.affineBaseChangeEquiv F K T.toGrp K).symm v) =
      coords _ _ U.weights (U.chart T hK e v) (ofAdd ξ) := by
  obtain ⟨w, hw⟩ := (coefficientPointEquiv F K T hK).surjective (Additive.ofMul v)
  rw [coefficientPointEquiv_apply] at hw
  rw [← show (coefficientEvaluation F K T w).toMul = v from congrArg Additive.toMul hw]
  clear hw
  induction w using TensorProduct.inductionOn with
  | tmul z ν =>
    obtain ⟨y, rfl⟩ := e.surjective ν
    rw [tensor_value, U.chart_tmul, he]
  | add x y hx hy =>
    simp only [map_add, toMul_add, map_mul, MonoidHom.mul_apply]
    exact (CocharacterDatum.characterValue_mul χ _ _).trans (congrArg₂ (· * ·) hx hy)

end LieTorusTwist

namespace LieGeometricCoordinates
variable {M : DiagramPinned F K} {x : Space M.group} (A : LieGeometricCoordinates M T)
  (p : LieSplitting (Points K M.group) (extend K M.group x)
    (affinePoints T.toGrp (CommAlgCat.of F K)))

/-- Realize the stabilizer coordinates by a torus embedding and the
conjugating element already used in the splitting. -/
structure Conjugated (A : LieGeometricCoordinates M T)
    (p : LieSplitting (Points K M.group) (extend K M.group x)
      (affinePoints T.toGrp (CommAlgCat.of F K))) where
  j : T.toGrp ⟶ M.group
  c : baseChanged F K T ≅ baseChanged F K M.pin.torus
  point : ∀ v, (p.e.symm v).val = v ≫ j.hom.hom
  conjugates : ConjugatesTori K j M.pin.inclusion p.g c
  ident : ∀ y : M.datum.Y, A.ident y ≫ c.hom = y

namespace Conjugated
variable {A p} (B : A.Conjugated p)

private theorem pairing (χ : M.datum.X) (y : M.datum.Y) :
    latticePairing _ (B.c.hom ≫ χ) (A.ident y) = M.datum.datum.toLinearMap χ y := by
  rw [latticePairing_apply, ← Category.assoc, B.ident]
  change latticePairing _ χ y = M.pin.rootDatum.toLinearMap χ y
  rw [M.pin.isRootDatum.1]

private theorem transport (v : affinePoints T.toGrp (CommAlgCat.of F K)) :
    p.g * (p.e.symm v).val * p.g⁻¹ = Lie.affineBaseChangeEquiv F K M.group K
      (((Lie.affineBaseChangeEquiv F K T.toGrp K).symm v ≫
        (CommGroupScheme.groupHom B.c.hom).hom.hom) ≫ M.pin.toSplitPinning.inclusion.hom.hom) := by
  let t := (Lie.affineBaseChangeEquiv F K T.toGrp K).symm v
  have e := congrArg (Lie.affineBaseChangeEquiv F K M.group K) (B.conjugates.apply K K t)
  dsimp only at e
  rw [← Category.assoc, _root_.map_mul, _root_.map_mul, map_inv,
    affineBaseChangeEquiv_comp_baseChange F K B.j,
    affineBaseChangeEquiv_constantPoint_sectionOver] at e
  unfold t at e
  rw [MulEquiv.apply_symm_apply] at e
  rw [B.point]
  exact e.symm

variable [IsGalois F K] (h : IsSplitTorus (baseChanged F L T).toGrp)
  (hp : IsSplitTorus (baseChanged F L M.pin.torus).toGrp)

include B in
theorem pin_value (a : LieLatticePoints (galoisMap F L K) K (A.twist h hp).pinned.weights) :
    ∃ t : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K,
      (A.coordinates h hp).pin p a =
        Lie.affineBaseChangeEquiv F K M.group K (t ≫ M.pin.toSplitPinning.inclusion.hom.hom) ∧
      ∀ χ : M.datum.X, Lie.characterValue χ t = coords _ _ (A.twist h hp).pinned.weights a (ofAdd χ) := by
  let U := A.twist h hp
  let e := U.chart T (lieSplitOver T h K) A.ident
  let v := e.symm ((coords _ _ U.weights).symm (coords _ _ U.pinned.weights a))
  have hv : (A.coordinates h hp).point p a = p.e.symm v := by
    simp only [Coordinates.point, MulEquiv.trans_apply, A.extend_coordinates]
    rfl
  refine ⟨(Lie.affineBaseChangeEquiv F K T.toGrp K).symm v ≫
    (CommGroupScheme.groupHom B.c.hom).hom.hom, ?_, ?_⟩
  · change p.g * ((A.coordinates h hp).point p a).val * p.g⁻¹ = _
    rw [hv]
    exact B.transport v
  intro χ
  refine (Lie.characterValue_comp B.c.hom χ
    ((Lie.affineBaseChangeEquiv F K T.toGrp K).symm v)).symm.trans ?_
  refine (U.chart_value (lieSplitOver T h K) A.ident _ χ (B.pairing χ) v).trans ?_
  change coords _ _ U.weights (e (e.symm _)) (ofAdd χ) = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

include B in
/-- Descend the pinned splitting from the conjugation of the two tori. -/
def splitting (hc : M.RationalChamber) (ht : IsTorus T.toGrp) :
    LiePinnedSplitting M (A.twist h hp) x T :=
  A.splitting h hp hc ht p (B.pin_value h hp)

end Conjugated
end LieGeometricCoordinates
end Langlands.Endoscopy.Weighted
