import Langlands.Global.NumberFieldAdeleModuleTopology
import Langlands.Global.AdelicFunctoriality.Inclusion

/-! # Adelic scalar extension of a finite algebra is a homeomorphism

Let `K → L` be an extension of number fields and `A` a finite-dimensional `L`-algebra, viewed also
as a `K`-algebra. Give `𝔸_K ⊗_K A` its `𝔸_K`-module topology and `𝔸_L ⊗_L A` its `𝔸_L`-module
topology. Every ring isomorphism `𝔸_K ⊗_K A ≃ 𝔸_L ⊗_L A` sending `x ⊗ a` to `x ⊗ a`, with `x`
included in `𝔸_L`, is a homeomorphism, and induces an isomorphism of topological groups on the
unit groups. -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct
open Langlands.Global Langlands.Global.AdelicFunctoriality

namespace Langlands.Shimura.HarrisClozel

section Topology

variable {K L A : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]
  [Ring A] [Algebra K A] [Algebra L A] [IsScalarTower K L A] [FiniteDimensional L A]
  [TopologicalSpace (Adeles K ⊗[K] A)] [IsModuleTopology (Adeles K) (Adeles K ⊗[K] A)]
  [TopologicalSpace (Adeles L ⊗[L] A)] [IsModuleTopology (Adeles L) (Adeles L ⊗[L] A)]

/-- A ring isomorphism of adelic scalar extensions sending `x ⊗ a` to `x ⊗ a`, with `x`
included in `𝔸_L`, is semilinear over the adelic inclusion. -/
def adelicTensorSemilinearMap (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a) :
    Adeles K ⊗[K] A →ₛₗ[adeleInclusion (K := K) (L := L)] Adeles L ⊗[L] A where
  toFun := Φ
  map_add' := map_add Φ
  map_smul' := fun c z => by
    induction z using TensorProduct.inductionOn with
    | tmul x a =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hΦ, hΦ, map_mul, TensorProduct.smul_tmul',
        smul_eq_mul]
    | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]

theorem continuous_adelicTensor (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a) :
    Continuous Φ := by
  let : ContinuousAdd (Adeles L ⊗[L] A) := IsModuleTopology.toContinuousAdd (Adeles L) _
  exact IsModuleTopology.continuous_of_linearMapₛₗ continuous_adeleInclusion
    (adelicTensorSemilinearMap Φ hΦ)

omit [FiniteDimensional K L] [FiniteDimensional L A]
  [TopologicalSpace (Adeles K ⊗[K] A)] [IsModuleTopology (Adeles K) (Adeles K ⊗[K] A)]
  [TopologicalSpace (Adeles L ⊗[L] A)] [IsModuleTopology (Adeles L) (Adeles L ⊗[L] A)] in
private theorem symm_tmul_one {ι : Type} [Fintype ι] [DecidableEq ι] (d : Module.Basis ι K L)
    (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a)
    (y : Adeles L) :
    Φ.symm (y ⊗ₜ[L] (1 : A)) =
      ∑ l, adeleBasisEquiv K L d y l • ((1 : Adeles K) ⊗ₜ[K] algebraMap L A (d l)) := by
  rw [RingEquiv.symm_apply_eq, map_sum]
  conv_lhs => rw [← (adeleBasisEquiv K L d).symm_apply_apply y, adeleBasisEquiv_symm_apply,
    TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hΦ, ← Algebra.smul_def,
    TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]

omit [FiniteDimensional K L]
  [TopologicalSpace (Adeles K ⊗[K] A)] [IsModuleTopology (Adeles K) (Adeles K ⊗[K] A)]
  [TopologicalSpace (Adeles L ⊗[L] A)] [IsModuleTopology (Adeles L) (Adeles L ⊗[L] A)] in
private theorem symm_eq_sum {κ : Type} [Fintype κ] (c : Module.Basis κ L A)
    (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a)
    (w : Adeles L ⊗[L] A) :
    Φ.symm w = ∑ j, Φ.symm ((c.baseChange (Adeles L)).repr w j ⊗ₜ[L] (1 : A)) *
      ((1 : Adeles K) ⊗ₜ[K] c j) := by
  conv_lhs => rw [← (c.baseChange (Adeles L)).sum_repr w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : Φ.symm ((1 : Adeles L) ⊗ₜ[L] c j) = (1 : Adeles K) ⊗ₜ[K] c j := by
    rw [RingEquiv.symm_apply_eq, hΦ, map_one]
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← h1,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem continuous_adelicTensor_symm (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a) :
    Continuous Φ.symm := by
  have : Module.Finite K A := Module.Finite.trans L A
  let : IsTopologicalRing (Adeles K ⊗[K] A) := IsModuleTopology.isTopologicalRing (Adeles K) _
  let d := Module.finBasis K L
  let c := Module.finBasis L A
  have hy : Continuous fun y : Adeles L => Φ.symm (y ⊗ₜ[L] (1 : A)) := by
    simp_rw [symm_tmul_one d Φ hΦ]
    exact continuous_finsetSum _ fun l _ => continuous_smul.comp
      (((continuous_apply l).comp (continuous_adeleBasisEquiv K L d)).prodMk continuous_const)
  have he : ⇑Φ.symm = fun w => ∑ j, Φ.symm ((c.baseChange (Adeles L)).repr w j ⊗ₜ[L] (1 : A)) *
      ((1 : Adeles K) ⊗ₜ[K] c j) := funext (symm_eq_sum c Φ hΦ)
  rw [he]
  exact continuous_finsetSum _ fun j _ =>
    (hy.comp (IsModuleTopology.continuous_of_linearMap
      ((c.baseChange (Adeles L)).coord j))).mul continuous_const

/-- **The adelic scalar extension homeomorphism.** A ring isomorphism
`𝔸_K ⊗_K A ≃ 𝔸_L ⊗_L A` sending `x ⊗ a` to `x ⊗ a` is a homeomorphism for the module
topologies. -/
def adelicTensorHomeomorph (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a) :
    Adeles K ⊗[K] A ≃ₜ Adeles L ⊗[L] A where
  toEquiv := Φ.toEquiv
  continuous_toFun := continuous_adelicTensor Φ hΦ
  continuous_invFun := continuous_adelicTensor_symm Φ hΦ

/-- **The adelic scalar extension on units.** The isomorphism of topological groups of units
induced by a ring isomorphism `𝔸_K ⊗_K A ≃ 𝔸_L ⊗_L A` sending `x ⊗ a` to `x ⊗ a`. -/
def adelicTensorUnitsEquiv (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a) :
    (Adeles K ⊗[K] A)ˣ ≃ₜ* (Adeles L ⊗[L] A)ˣ where
  toMulEquiv := Units.mapEquiv Φ.toMulEquiv
  continuous_toFun :=
    Continuous.units_map Φ.toMulEquiv.toMonoidHom (continuous_adelicTensor Φ hΦ)
  continuous_invFun :=
    Continuous.units_map Φ.symm.toMulEquiv.toMonoidHom (continuous_adelicTensor_symm Φ hΦ)

@[simp] theorem adelicTensorUnitsEquiv_val (Φ : Adeles K ⊗[K] A ≃+* Adeles L ⊗[L] A)
    (hΦ : ∀ (x : Adeles K) (a : A), Φ (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a)
    (u : (Adeles K ⊗[K] A)ˣ) :
    ((adelicTensorUnitsEquiv Φ hΦ u : (Adeles L ⊗[L] A)ˣ) : Adeles L ⊗[L] A) = Φ u :=
  rfl

end Topology

end Langlands.Shimura.HarrisClozel
