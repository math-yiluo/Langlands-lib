import Langlands.Endoscopy.LieGlobal.LocalPhase
import Langlands.Global.RankinSelberg.SchwartzBruhatProof.Duality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # The product formula for local realizations of a rational pairing -/

noncomputable section
open scoped TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.SchwartzBruhatProof Theta

universe u w t

/-- One rational diagonalization computes the Weil index on every local
realization of the pairing. The resulting local constants have product one. -/
def RationalWeilStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] [NumberField.IsTotallyComplex k]
    (ψ : AddChar (Adeles k) ℂ) (hψ : IsStandardAdditiveCharacter k ψ)
    {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (B : LinearMap.BilinForm k V), B.IsSymm → B.Nondegenerate →
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V, B.IsOrthoᵢ b ∧
      let c := fun v => ∏ i, weilIndex (fun x : FiniteCompletion k v =>
        (localComponent ψ hψ v).complex (algebraMap k (FiniteCompletion k v) (B (b i) (b i)) * x ^ 2 / 2))
      (∀ v, ‖c v‖ = 1) ∧
      (∀ (v : FinitePlace k) {E : Type t} [AddCommGroup E] [Module (FiniteCompletion k v) E]
        [TopologicalSpace E] [IsModuleTopology (FiniteCompletion k v) E]
        (e : (FiniteCompletion k v ⊗[k] V) ≃ₗ[FiniteCompletion k v] E)
        (C : LinearMap.BilinForm (FiniteCompletion k v) E),
        (∀ x y : V, C (e (1 ⊗ₜ[k] x)) (e (1 ⊗ₜ[k] y)) =
          algebraMap k (FiniteCompletion k v) (B x y)) →
        let q := fun z : E => (localComponent ψ hψ v).complex (C z z / 2)
        IsCharacterOfSecondDegree q ∧ weilIndex q = c v) ∧
      ∃ S : Finset (FinitePlace k), (∀ v ∉ S, c v = 1) ∧
        ∀ T : Finset (FinitePlace k), S ⊆ T → ∏ v ∈ T, c v = 1

end Langlands.Endoscopy.LieGlobal
