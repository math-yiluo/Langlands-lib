import Langlands.Global.RankinSelberg.SchwartzBruhatProof.Duality
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Self-duality of integral local lattices away from finitely many places -/

noncomputable section
open scoped TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.SchwartzBruhatProof

universe u w t s

/-- The lattice of integral coordinates in any rational basis is compact open
and self-dual at almost all finite places, uniformly in the local realization. -/
def IntegralDualityStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    (ψ : AddChar (Adeles k) ℂ) (hψ : IsStandardAdditiveCharacter k ψ)
    {V : Type w} [AddCommGroup V] [Module k V]
    {ι : Type s} [Fintype ι] (b : Module.Basis ι k V)
    (B : LinearMap.BilinForm k V), B.Nondegenerate →
    ∀ᶠ v : FinitePlace k in Filter.cofinite,
      ∀ {E : Type t} [AddCommGroup E] [Module (FiniteCompletion k v) E]
        [TopologicalSpace E] [IsModuleTopology (FiniteCompletion k v) E]
        (e : (FiniteCompletion k v ⊗[k] V) ≃ₗ[FiniteCompletion k v] E)
        (C : LinearMap.BilinForm (FiniteCompletion k v) E),
        (∀ x y : V, C (e (1 ⊗ₜ[k] x)) (e (1 ⊗ₜ[k] y)) =
          algebraMap k (FiniteCompletion k v) (B x y)) →
        let a := (b.baseChange (FiniteCompletion k v)).map e
        let L := {x : E | ∀ i, a.repr x i ∈ v.adicCompletionIntegers k}
        IsCompact L ∧ IsOpen L ∧
          ∀ y, (∀ x ∈ L, (localComponent ψ hψ v).complex (C x y) = 1) ↔ y ∈ L

end Langlands.Endoscopy.LieGlobal
