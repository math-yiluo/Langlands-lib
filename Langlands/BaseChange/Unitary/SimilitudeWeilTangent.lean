import Langlands.BaseChange.Unitary.SimilitudeTangentComparison
import Langlands.BaseChange.Unitary.SimilitudeWeilPoints

/-! # The tangent space of the restricted similitude group -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

variable {k L B I F S : Type u} [Field k] [Field L] [Algebra k L]
  [Ring B] [Algebra k B] [Fintype I] (b : Module.Basis I k B) (s : AlgebraInvolution k B)
  [Field F] [Algebra k F] [CommRing S] [Algebra k S] [Algebra F S] [IsScalarTower k F S]
  (e : F ⊗[k] L ≃ₐ[F] S)

local notation "G" => groupScheme b s
local notation "H" => AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
local notation "C" => CommRingCat.of k

private def dualCoefficientEquiv {P Q : Type u} [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q] (a : P ≃ₐ[k] Q) : DualNumber P ≃ₐ[k] DualNumber Q where
  __ := GeneralLinear.DualNumber.coefficientAlgMap (R := C) a.toAlgHom
  invFun := GeneralLinear.DualNumber.coefficientAlgMap (R := C) a.symm.toAlgHom
  left_inv z := TrivSqZeroExt.ext (a.symm_apply_apply z.fst) (a.symm_apply_apply z.snd)
  right_inv z := TrivSqZeroExt.ext (a.apply_symm_apply z.fst) (a.apply_symm_apply z.snd)

private def dualTestEquiv : DualNumber F ⊗[k] L ≃ₐ[k] DualNumber S :=
  (dualNumberTensor (k := k) (S := F) (A := L)).trans
    (dualCoefficientEquiv (e.restrictScalars k))

private theorem dualTestEquiv_tmul (z : DualNumber F) (a : L) :
    dualTestEquiv e (z ⊗ₜ[k] a) = (e (z.fst ⊗ₜ[k] a), e (z.snd ⊗ₜ[k] a)) := rfl

private theorem dualTestEquiv_reduce :
    (TrivSqZeroExt.fstHom k S S).comp (dualTestEquiv e).toAlgHom =
      (e.restrictScalars k).toAlgHom.comp
        (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k F F) (AlgHom.id k L)) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul z a => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem dualTestEquiv_constant :
    (dualTestEquiv e).toAlgHom.comp
        (Algebra.TensorProduct.map (TrivSqZeroExt.inlAlgHom k F F) (AlgHom.id k L)) =
      (TrivSqZeroExt.inlAlgHom k S S).comp (e.restrictScalars k).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul z a =>
    change (dualTestEquiv e (TrivSqZeroExt.inl z ⊗ₜ[k] a)) = TrivSqZeroExt.inl (e (z ⊗ₜ[k] a))
    rw [dualTestEquiv_tmul]
    apply TrivSqZeroExt.ext
    · rfl
    · change e ((0 : F) ⊗ₜ[k] a) = 0
      rw [TensorProduct.zero_tmul, map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem dualTestEquiv_scale (c : F) :
    (dualTestEquiv e).toAlgHom.comp
        (Algebra.TensorProduct.map (GeneralLinear.DualNumber.epsilonScaleAlg (R := C) c)
          (AlgHom.id k L)) =
      ((GeneralLinear.DualNumber.epsilonScale (algebraMap F S c)).restrictScalars k).comp
        (dualTestEquiv e).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul z a =>
    change dualTestEquiv e (GeneralLinear.DualNumber.epsilonScale c z ⊗ₜ[k] a) =
      GeneralLinear.DualNumber.epsilonScale (algebraMap F S c) (dualTestEquiv e (z ⊗ₜ[k] a))
    rw [dualTestEquiv_tmul, dualTestEquiv_tmul]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mk, GeneralLinear.DualNumber.epsilonScale_fst]
    · simp only [TrivSqZeroExt.snd_mk, GeneralLinear.DualNumber.epsilonScale_snd]
      exact (e.toLinearMap.map_smul c (z.snd ⊗ₜ[k] a)).trans (Algebra.smul_def _ _)
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem dualTestEquiv_galois (a : L ≃ₐ[k] L) (γ : S ≃ₐ[F] S)
    (h : ∀ (x : F) (y : L), e (x ⊗ₜ[k] a y) = γ (e (x ⊗ₜ[k] y))) :
    (dualTestEquiv e).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (DualNumber F)) a.toAlgHom) =
      (GeneralLinear.DualNumber.coefficientAlgMap (R := C) (γ.restrictScalars k).toAlgHom).comp
        (dualTestEquiv e).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul z y =>
    change dualTestEquiv e (z ⊗ₜ[k] a y) =
      GeneralLinear.DualNumber.coefficientAlgMap (R := C) (γ.restrictScalars k).toAlgHom
        (dualTestEquiv e (z ⊗ₜ[k] y))
    rw [dualTestEquiv_tmul, dualTestEquiv_tmul]
    exact TrivSqZeroExt.ext (h z.fst y) (h z.snd y)
  | add z w hz hw => simp only [map_add, hz, hw]

variable [FiniteDimensional k L]

/-- Tensor coordinates identify the ordinary and infinitesimal test points
of the restricted group with similitudes over the corresponding coefficient algebras. -/
def restrictedTangentPointModel : TangentPointModel H s F S where
  base := (restrictedPointsEquiv (L := L) b s F).trans (s.pointsEquiv (e.restrictScalars k))
  dual := (restrictedPointsEquiv (L := L) b s (DualNumber F)).trans
    (s.pointsEquiv (dualTestEquiv e))
  reduction p := by
    change s.pointsMap (TrivSqZeroExt.fstHom k S S)
        (s.pointsMap (dualTestEquiv e).toAlgHom
          (restrictedPointsEquiv (L := L) b s (DualNumber F) p)) =
      s.pointsMap (e.restrictScalars k).toAlgHom
        (restrictedPointsEquiv (L := L) b s F
          ((H).affinePointMap (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k F F)) p))
    rw [restrictedPointsEquiv_naturality, pointsMap_apply_apply, pointsMap_apply_apply,
      dualTestEquiv_reduce]
  constant g := by
    change s.pointsMap (dualTestEquiv e).toAlgHom
        (restrictedPointsEquiv (L := L) b s (DualNumber F)
          ((H).affinePointMap (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k F F)) g)) =
      s.pointsMap (TrivSqZeroExt.inlAlgHom k S S)
        (s.pointsMap (e.restrictScalars k).toAlgHom (restrictedPointsEquiv (L := L) b s F g))
    rw [restrictedPointsEquiv_naturality, pointsMap_apply_apply, pointsMap_apply_apply,
      dualTestEquiv_constant]
  scale c p := by
    change s.pointsMap (dualTestEquiv e).toAlgHom
        (restrictedPointsEquiv (L := L) b s (DualNumber F)
          ((H).affinePointMap
            (CommAlgCat.ofHom (GeneralLinear.DualNumber.epsilonScaleAlg (R := C) c)) p)) =
      s.pointsMap ((GeneralLinear.DualNumber.epsilonScale (algebraMap F S c)).restrictScalars k)
        (s.pointsMap (dualTestEquiv e).toAlgHom
          (restrictedPointsEquiv (L := L) b s (DualNumber F) p))
    rw [restrictedPointsEquiv_naturality, pointsMap_apply_apply, pointsMap_apply_apply,
      dualTestEquiv_scale]

/-- The Galois action on the dual-number test agrees with the extension of
the coefficient automorphism to each dual-number coefficient. -/
theorem restrictedTangentPointModel_dual_galois (a : L ≃ₐ[k] L) (γ : S ≃ₐ[F] S)
    (h : ∀ (x : F) (y : L), e (x ⊗ₜ[k] a y) = γ (e (x ⊗ₜ[k] y)))
    (p : Lie.AffinePoints H (DualNumber F)) :
    (restrictedTangentPointModel b s e).dual
        ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G a) _ p) =
      s.pointsMap (GeneralLinear.DualNumber.coefficientAlgMap (R := C) (γ.restrictScalars k).toAlgHom)
        ((restrictedTangentPointModel b s e).dual p) := by
  change s.pointsMap (dualTestEquiv e).toAlgHom
      (restrictedPointsEquiv (L := L) b s (DualNumber F)
        ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G a) _ p)) =
    s.pointsMap (GeneralLinear.DualNumber.coefficientAlgMap (R := C) (γ.restrictScalars k).toAlgHom)
      (s.pointsMap (dualTestEquiv e).toAlgHom (restrictedPointsEquiv (L := L) b s (DualNumber F) p))
  rw [restrictedPointsEquiv_galois, pointsMap_apply_apply, pointsMap_apply_apply,
    dualTestEquiv_galois e a γ h]

end Langlands.Shimura.AlgebraInvolution.SchemeModel
