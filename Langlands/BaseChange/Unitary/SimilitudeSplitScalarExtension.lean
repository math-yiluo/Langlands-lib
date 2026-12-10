import Langlands.BaseChange.Unitary.SimilitudeSplitCoefficients
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Scalar extension of split similitude coefficients -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)
  (P : D.base.SplitCoefficients)

local instance : Algebra F D.base.M := D.base.scalar.toAlgebra

private def splitAlgEquiv : D.base.M ≃ₐ[F] F × F :=
  AlgEquiv.ofRingEquiv (f := P.ringEquiv) P.scalar_apply

private def upperRingEquiv : D.upper.M ≃+* D.extension.L × D.extension.L :=
  let e := (Algebra.TensorProduct.rid F F D.extension.L).toRingEquiv
  D.tensorCoordinates.symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : D.extension.L ≃ₐ[F] D.extension.L)
      (D.splitAlgEquiv P)).toRingEquiv.trans <|
    (Algebra.TensorProduct.prodRight F F D.extension.L F F).toRingEquiv.trans
      (RingEquiv.prodCongr e e)

private theorem upperRingEquiv_tmul (s : D.extension.L) (m : D.base.M) :
    D.upperRingEquiv P (D.tensorCoordinates (s ⊗ₜ[F] m)) =
      (algebraMap F D.extension.L (P.ringEquiv m).1 * s,
       algebraMap F D.extension.L (P.ringEquiv m).2 * s) := by
  rw [upperRingEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  let e := (Algebra.TensorProduct.rid F F D.extension.L).toRingEquiv
  change (RingEquiv.prodCongr e e) ((Algebra.TensorProduct.prodRight F F D.extension.L F F)
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : D.extension.L ≃ₐ[F] D.extension.L)
      (D.splitAlgEquiv P)) (s ⊗ₜ[F] m))) = _
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change (RingEquiv.prodCongr e e) ((Algebra.TensorProduct.prodRight F F D.extension.L F F)
    (s ⊗ₜ[F] P.ringEquiv m)) = _
  rw [Algebra.TensorProduct.prodRight_tmul]
  change (Algebra.TensorProduct.rid F F D.extension.L (s ⊗ₜ[F] (P.ringEquiv m).1),
    Algebra.TensorProduct.rid F F D.extension.L (s ⊗ₜ[F] (P.ringEquiv m).2)) = _
  simp [Algebra.smul_def]

/-- Tensor extension of the split coordinates, with the original first factor still first. -/
def upperSplitCoefficients : D.upper.SplitCoefficients where
  ringEquiv := D.upperRingEquiv P
  scalar_apply s := by
    rw [show D.upper.scalar s = D.tensorCoordinates (s ⊗ₜ[F] (1 : D.base.M)) by
      rw [D.tensorCoordinates_tmul, map_one, mul_one]]
    rw [D.upperRingEquiv_tmul, map_one]
    apply Prod.ext <;> simp
  conjugation_apply x := by
    have hfix (s : D.extension.L) :
        D.upper.unitary.coefficientConjugation (D.upper.scalar s) = D.upper.scalar s :=
      (D.upper.fixedCoefficients _).mpr ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := D.tensorCoordinates.surjective x
    induction t using TensorProduct.inductionOn with
    | tmul s m =>
      have hconj :
          D.upper.unitary.coefficientConjugation (D.tensorCoordinates (s ⊗ₜ[F] m)) =
            D.tensorCoordinates (s ⊗ₜ[F] D.base.unitary.coefficientConjugation m) := by
        simp only [D.tensorCoordinates_tmul, map_mul, hfix]
        exact congrArg (D.upper.scalar s * ·) (D.coefficientExtend_conj m).symm
      rw [hconj, D.upperRingEquiv_tmul, D.upperRingEquiv_tmul, P.conjugation_apply]
      rfl
    | add x y hx hy =>
      rw [D.tensorCoordinates.map_add x y, map_add D.upper.unitary.coefficientConjugation,
        map_add (D.upperRingEquiv P), map_add (D.upperRingEquiv P), hx, hy]
      rfl

@[simp] theorem upperSplitCoefficients_extend (m : D.base.M) :
    (D.upperSplitCoefficients P).ringEquiv (D.coefficientExtend m) =
      (P.ringEquiv m).map (algebraMap F D.extension.L) (algebraMap F D.extension.L) := by
  change D.upperRingEquiv P (D.coefficientExtend m) = _
  rw [show D.coefficientExtend m = D.tensorCoordinates ((1 : D.extension.L) ⊗ₜ[F] m) by
    rw [D.tensorCoordinates_tmul, map_one, one_mul]]
  simp [D.upperRingEquiv_tmul, Prod.map]

@[simp] theorem upperSplitCoefficients_action (m : D.upper.M) :
    (D.upperSplitCoefficients P).ringEquiv (D.coefficientAction m) =
      ((D.upperSplitCoefficients P).ringEquiv m).map D.generator D.generator := by
  change D.upperRingEquiv P (D.coefficientAction m) = (D.upperRingEquiv P m).map _ _
  obtain ⟨t, rfl⟩ := D.tensorCoordinates.surjective m
  induction t using TensorProduct.inductionOn with
  | tmul s m =>
    have haction :
        D.coefficientAction (D.tensorCoordinates (s ⊗ₜ[F] m)) =
          D.tensorCoordinates (D.generator s ⊗ₜ[F] m) := by
      simp only [D.tensorCoordinates_tmul, map_mul,
        D.coefficientAction_scalar, D.coefficientAction_extend]
    simp [haction, D.upperRingEquiv_tmul, Prod.map]
  | add x y hx hy =>
    rw [map_add D.tensorCoordinates, map_add D.coefficientAction,
      map_add (D.upperRingEquiv P), map_add (D.upperRingEquiv P), hx, hy]
    apply Prod.ext <;> simp [Prod.map]

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
