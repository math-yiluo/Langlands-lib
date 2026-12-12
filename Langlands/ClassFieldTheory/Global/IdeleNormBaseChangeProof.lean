import Langlands.ClassFieldTheory.Global.CohomologyTowerProof
import Langlands.ClassFieldTheory.Global.IdeleNormBaseChange
import Langlands.Global.NumberFieldAdeleContinuousTensor
import Langlands.Global.NumberFieldAdeleTensorNorm

/-! # Base change of the idèle norm -/

noncomputable section

set_option autoImplicit false

open NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField TensorProduct

namespace Langlands.ClassFieldTheory.Global

universe u

variable {k K M P : Type u} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field M] [NumberField M] [Field P] [NumberField P]
  [Algebra k K] [Algebra k M] [Algebra k P] [Algebra K P] [Algebra M P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsPushout k M K P]

private theorem adeleNorm_baseChange (a : Adeles M) :
    adeleNorm (K := K) (L := P) (adeleInclusion (K := M) a) =
      adeleInclusion (K := k) (adeleNorm (K := k) (L := M) a) := by
  let : Algebra k (Adeles K) :=
    ((algebraMap K (Adeles K)).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K (Adeles K) := IsScalarTower.of_algebraMap_eq' rfl
  let g : Adeles k →ₐ[k] Adeles K := adeleInclusionAlgHom k K
  let e := (Algebra.IsPushout.cancelBaseChangeAlg k M K P (Adeles K)).symm
  have et (x : M) (b : Adeles K) :
      e (x ⊗ₜ[k] b) = algebraMap M P x ⊗ₜ[K] b :=
    Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul ..
  let e' : Adeles K ⊗[k] M ≃ₐ[Adeles K] Adeles K ⊗[K] P :=
    { (Algebra.TensorProduct.comm k (Adeles K) M).toRingEquiv.trans
        (e.toRingEquiv.trans (Algebra.TensorProduct.comm K P (Adeles K)).toRingEquiv) with
      commutes' := fun b => by
        change (Algebra.TensorProduct.comm K P (Adeles K))
          (e ((Algebra.TensorProduct.comm k (Adeles K) M) (b ⊗ₜ[k] (1 : M)))) =
            b ⊗ₜ[K] (1 : P)
        rw [Algebra.TensorProduct.comm_tmul, et, map_one, Algebra.TensorProduct.comm_tmul] }
  let f := Algebra.TensorProduct.lTensor (S := M) M g
  have hf (z : M ⊗[k] Adeles k) :
      numberFieldAdeleTensorEquiv K P (e (f z)) =
        adeleInclusion (K := M) (L := P) (numberFieldAdeleTensorEquiv k M z) := by
    induction z with
    | tmul x b =>
      change numberFieldAdeleTensorEquiv K P (e (x ⊗ₜ[k] g b)) = _
      simp only [et, numberFieldAdeleTensorEquiv_tmul, map_mul, adeleInclusion_diagonal]
      change algebraMap P (Adeles P) (algebraMap M P x) *
          adeleInclusion (K := K) (L := P) (adeleInclusion (K := k) (L := K) b) =
        algebraMap P (Adeles P) (algebraMap M P x) *
          adeleInclusion (K := M) (L := P) (adeleInclusion (K := k) (L := M) b)
      simp only [adeleInclusion_trans]
    | add z w hz hw =>
      simp only [map_add, hz, hw]
  obtain ⟨z, rfl⟩ := (numberFieldAdeleTensorEquiv k M).surjective a
  rw [← hf, ← numberFieldAdeleTensorNorm_eq, ← numberFieldAdeleTensorNorm_eq]
  change Langlands.Algebra.tensorNorm K P (Adeles K) (e (f z)) =
    g (Langlands.Algebra.tensorNorm k M (Adeles k) z)
  rw [← Langlands.Algebra.tensorNorm_naturality g]
  have he : e' (Algebra.TensorProduct.comm k M (Adeles K) (f z)) =
      Algebra.TensorProduct.comm K P (Adeles K) (e (f z)) := by
    change (Algebra.TensorProduct.comm K P (Adeles K))
      (e ((Algebra.TensorProduct.comm k (Adeles K) M)
        ((Algebra.TensorProduct.comm k M (Adeles K)) (f z)))) = _
    rw [← Algebra.TensorProduct.comm_symm k M (Adeles K), AlgEquiv.symm_apply_apply]
  change Algebra.norm (Adeles K) (Algebra.TensorProduct.comm K P (Adeles K) (e (f z))) =
    Algebra.norm (Adeles K) (Algebra.TensorProduct.comm k M (Adeles K) (f z))
  rw [← he, Algebra.norm_eq_of_algEquiv e']

/-- In a pushout square of number fields, the idèle norm commutes with the
inclusions induced by scalar extension. -/
theorem ideleNorm_baseChange : IdeleNormBaseChange k K M P :=
  fun a => Units.ext (adeleNorm_baseChange a.val)

end Langlands.ClassFieldTheory.Global
