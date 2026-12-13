import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.ClassFieldTheory.Global.CyclicHasseNormProof
import Langlands.Global.NumberFieldAdeleTensorNorm
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction

/-! # Cyclic norms after extending the coefficient field -/

noncomputable section

open NumberField
open Langlands.ClassFieldTheory.Global Langlands.Global Langlands.Algebra
open scoped NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {k L T B : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra k T]

/-- A subfield of the algebra stays a field after extension if the
extended algebra is division. -/
theorem isField_tensor_of_division [Ring B] [Algebra k B] [Nontrivial B]
    [FiniteDimensional k L] (i : T →ₐ[k] B) (h : ∀ x : L ⊗[k] B, x ≠ 0 → IsUnit x) :
    IsField (T ⊗[k] L) := by
  let : DivisionRing (L ⊗[k] B) := DivisionRing.ofIsUnitOrEqZero fun z =>
    (eq_or_ne z 0).elim Or.inr fun hz => Or.inl (h z hz)
  let j := Algebra.TensorProduct.lTensor (S := L) L i
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap i.injective
  let : IsDomain (L ⊗[k] T) := Function.Injective.isDomain j hj
  exact (Algebra.TensorProduct.comm k L T).toMulEquiv.isField_congr.mp
    (Algebra.TensorProduct.isField_of_isAlgebraic k L T
      (Or.inl (inferInstance : Algebra.IsAlgebraic k L)))

variable [NumberField k] [NumberField T] [FiniteDimensional k L]

/-- Tensor form of the cyclic Hasse norm theorem. The coefficient extension
is required to remain a field. -/
theorem exists_norm_of_adelic_tensorNorm {σ : L ≃ₐ[k] L} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l) (hfield : IsField (T ⊗[k] L)) (a : Tˣ)
    (u : (L ⊗[k] (T ⊗[k] Adeles k))ˣ)
    (hu : tensorNormUnits k L (T ⊗[k] Adeles k) u =
      Units.map (algebraMap T (T ⊗[k] Adeles k)) a) :
    ∃ b : (T ⊗[k] L)ˣ, Units.map (Algebra.norm T) b = a := by
  let : Field (T ⊗[k] L) := hfield.toField
  let : NumberField (T ⊗[k] L) := NumberField.of_module_finite T _
  let τ := Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) σ
  have hτ : IsCyclicAlgebra τ l := TraceFormula.isCyclicAlgebra_tensorCongr σ l hσ
  let : IsGalois T (T ⊗[k] L) := hτ.isGalois
  let : IsCyclic (T ⊗[k] L ≃ₐ[T] T ⊗[k] L) := isCyclic_of_orderOf_eq_card τ (by
    rw [IsGalois.card_aut_eq_finrank, hτ.2.1, hτ.2.2.2.1])
  let : Algebra k (Adeles T) := Algebra.compHom (Adeles T) (algebraMap k T)
  let : IsScalarTower k T (Adeles T) := IsScalarTower.of_algebraMap_eq' rfl
  let f := (numberFieldAdeleTensorEquiv k T).restrictScalars k
  let v := Units.map (Algebra.TensorProduct.lTensor (S := L) L f.toAlgHom).toMonoidHom u
  have hv : tensorNormUnits k L (Adeles T) v = IdeleGroup.unitEmbedding (𝓞 T) T a := by
    rw [show tensorNormUnits k L (Adeles T) v = _ from
      tensorNormUnits_naturality f.toAlgHom u, hu]
    exact Units.ext ((numberFieldAdeleTensorEquiv k T).commutes a.val)
  let e := Algebra.TensorProduct.cancelBaseChange k T (Adeles T) (Adeles T) L
  let w := Units.map (Algebra.TensorProduct.comm k L (Adeles T)).toMonoidHom v
  let z := Units.map (Algebra.TensorProduct.comm T (Adeles T) (T ⊗[k] L)).toMonoidHom
    (Units.map e.symm.toMonoidHom w)
  refine cyclicHasseNorm T (T ⊗[k] L) a
    (Units.map (numberFieldAdeleTensorEquiv T (T ⊗[k] L)).toMonoidHom z) ?_
  rw [← numberFieldAdeleTensorNormUnits_eq, ← hv]
  apply Units.ext
  change Algebra.norm (Adeles T) ((Algebra.TensorProduct.comm T (Adeles T) (T ⊗[k] L)).symm
      ((Algebra.TensorProduct.comm T (Adeles T) (T ⊗[k] L)) (e.symm w.val))) =
    Algebra.norm (Adeles T) w.val
  rw [AlgEquiv.symm_apply_apply, Algebra.norm_eq_of_algEquiv e.symm]

end Langlands.BaseChange.Unitary
