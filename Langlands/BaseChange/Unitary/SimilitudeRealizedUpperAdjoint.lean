import Langlands.BaseChange.Unitary.SimilitudeRealizedUpperCoefficients
import Langlands.GroupScheme.Quaternionic.TensorMatrixComparison
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower

/-! # The extended maximal-Witt chart at the realized place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Langlands.Shimura Langlands.Shimura.FiniteUnitary Langlands.Global NumberField
open _root_.Algebra
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "Z₀" => LocalCenter k M D.v₀
local notation "B₀" => LocalAlgebra k B D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "Z₁" => (T₀ ⊗[K₀] Z₀)
local notation "B₁" => (T₀ ⊗[k] B)
local notation "σ₀" => localInvolution D.involution D.v₀
local notation "σ₁" => D.involution.involution.baseChange T₀
local notation "c₀" => localConjugation k M D.v₀
local notation "c₁" => AlgebraInvolution.baseChange (localConjugation k M D.v₀) T₀

open Langlands.GroupScheme.Quaternionic in
/-- Extend a chosen maximal-Witt chart to the upper completed scalar algebra. -/
def realizedUpperAdjointChart (q : B₀ ≃ₐ[K₀] Matrix (Fin n) (Fin n) Z₀) :
    B₁ ≃ₐ[T₀] Matrix (Fin n) (Fin n) Z₁ := by
  let t := AlgebraInvolution.baseChangeTowerEquiv k K₀ T₀ B
  let u := Algebra.TensorProduct.congr (AlgEquiv.refl : T₀ ≃ₐ[T₀] T₀) q
  let v := TensorMatrix.equiv (K := K₀) (D := Z₀) T₀ (Fin n)
  let w := (t.trans u).toRingEquiv.trans v.toRingEquiv
  refine AlgEquiv.ofRingEquiv (f := w) fun s => ?_
  rw [Algebra.TensorProduct.algebraMap_apply]
  change v ((t.trans u) ((algebraMap T₀ T₀ s) ⊗ₜ[k] (1 : B))) = _
  rw [AlgEquiv.trans_apply, AlgebraInvolution.baseChangeTowerEquiv_tmul]
  change v (s ⊗ₜ[K₀] q ((1 : K₀) ⊗ₜ[k] (1 : B))) = _
  rw [← Algebra.TensorProduct.one_def, map_one, TensorMatrix.equiv_tmul]
  ext i j
  change (s ⊗ₜ[K₀] ((1 : Matrix (Fin n) (Fin n) Z₀) i j)) =
    (algebraMap T₀ (Matrix (Fin n) (Fin n) Z₁) s) i j
  by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, h,
    Algebra.TensorProduct.algebraMap_apply]

@[simp] theorem realizedUpperAdjointChart_tmul
    (q : B₀ ≃ₐ[K₀] Matrix (Fin n) (Fin n) Z₀) (s : T₀) (b : B) (i j : Fin n) :
    realizedUpperAdjointChart D q (s ⊗ₜ[k] b) i j =
      s ⊗ₜ[K₀] q ((1 : K₀) ⊗ₜ[k] b) i j := rfl

/-- The extension of the chart still identifies the two adjoints. -/
theorem realizedUpperAdjointChart_involution
    (q : B₀ ≃ₐ[K₀] Matrix (Fin n) (Fin n) Z₀)
    (hq : ∀ b, q (σ₀ b) = maxWittAdjoint c₀ n (q b)) (b : B₁) :
    realizedUpperAdjointChart D q (σ₁ b) = maxWittAdjoint c₁ n (realizedUpperAdjointChart D q b) := by
  induction b using TensorProduct.inductionOn with
  | tmul s b =>
    ext i j
    have hb := congrArg (fun m : Matrix (Fin n) (Fin n) Z₀ => m i j) (hq ((1 : K₀) ⊗ₜ[k] b))
    change q ((1 : K₀) ⊗ₜ[k] D.involution.involution b) i j = _ at hb
    rw [SimilitudeModel.maxWittAdjoint_entry] at hb
    rw [AlgebraInvolution.baseChange_tmul, realizedUpperAdjointChart_tmul,
      SimilitudeModel.maxWittAdjoint_entry, realizedUpperAdjointChart_tmul,
      AlgebraInvolution.baseChange_tmul, hb]
  | add b b' h h' => simp only [map_add, h, h']

attribute [local instance] upperScalarTopology upperCoefficientTopology

private local instance upperAlgebraTopology : TopologicalSpace B₁ := moduleTopology T₀ B₁

set_option maxHeartbeats 800000 in
/-- For the scalar-module topology on the adjoint algebra and the coefficient-module topology
on matrix entries, the upper chart is continuous in both directions. -/
theorem realizedUpperAdjointChart_continuous
    (q : B₀ ≃ₐ[K₀] Matrix (Fin n) (Fin n) Z₀) :
    Continuous (realizedUpperAdjointChart D q) ∧ Continuous (realizedUpperAdjointChart D q).symm := by
  let : IsTopologicalRing T₀ := IsModuleTopology.isTopologicalRing K₀ T₀
  let : IsTopologicalRing Z₁ := IsModuleTopology.isTopologicalRing K₀ Z₁
  let : ContinuousAdd B₁ := IsModuleTopology.toContinuousAdd T₀ B₁
  let hTZ : Continuous (algebraMap T₀ Z₁) :=
    IsModuleTopology.continuous_of_linearMap (IsScalarTower.toAlgHom K₀ T₀ Z₁).toLinearMap
  let : ContinuousSMul T₀ Z₁ := continuousSMul_of_algebraMap T₀ Z₁ hTZ
  let : ContinuousSMul T₀ (Matrix (Fin n) (Fin n) Z₁) :=
    inferInstanceAs (ContinuousSMul T₀ (Fin n → Fin n → Z₁))
  let : IsModuleTopology K₀ (Matrix (Fin n) (Fin n) Z₁) :=
    inferInstanceAs (IsModuleTopology K₀ (Fin n → Fin n → Z₁))
  let hKT : Continuous (algebraMap K₀ T₀) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap K₀ T₀)
  let : ContinuousSMul K₀ B₁ := ⟨by
    have h := (IsModuleTopology.toContinuousSMul T₀ B₁).continuous_smul
    have hSnd : Continuous (Prod.snd : K₀ × B₁ → B₁) := continuous_snd
    simpa only [Function.comp_def, algebraMap_smul] using
      h.comp ((hKT.comp continuous_fst).prodMk hSnd)⟩
  exact ⟨IsModuleTopology.continuous_of_linearMap (realizedUpperAdjointChart D q).toLinearMap,
    IsModuleTopology.continuous_of_linearMap
      ((realizedUpperAdjointChart D q).symm.toLinearMap.restrictScalars K₀)⟩

end Langlands.BaseChange.Unitary
