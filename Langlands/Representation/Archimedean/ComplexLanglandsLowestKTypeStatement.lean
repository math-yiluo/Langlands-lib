import Langlands.Representation.Archimedean.ComplexGenericParameterReduction
import Langlands.Representation.Archimedean.GLTensorPRVStatement

/-!
# The lowest `U(n)`-type of a Langlands quotient of `GL_n(ℂ)`

For complex characters `d_i : z ↦ (z/|z|)^{l_i} |z|^{2 t_i}` in the Langlands order, the
`U(n)`-types of the standard module are the irreducible representations of `U(n)` having
`(l_1, …, l_n)` as a weight; its lowest `U(n)`-type has highest weight the decreasing
rearrangement of `(l_1, …, l_n)`, and occurs with multiplicity one. The statement of this file
says that this `U(n)`-type occurs in every irreducible quotient of the standard module, in the
form: such a quotient contains a highest weight vector of that weight for the complexified
action of `𝔲(n)`.

This file states the result and does not prove it.
-/

noncomputable section

open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean

universe u

/-- The action of `Z ∈ 𝔤𝔩_n(ℂ) = 𝔲(n) ⊗_ℝ ℂ` through `π`: writing `Z = X + i Y` with
`X = (Z - Zᴴ)/2` and `Y = (Z + Zᴴ)/(2i)` skew-Hermitian, it is `π(1 ⊗ X + i ⊗ Y)`. For a
skew-Hermitian `X` this is `π(1 ⊗ X)`, the derivative of the action of `U(n)`. -/
def complexCompactAction {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ V :=
  π ((1 : ℂ) ⊗ₜ[ℝ] ((2 : ℂ)⁻¹ • (Z - Zᴴ)) +
    Complex.I ⊗ₜ[ℝ] ((2 * Complex.I)⁻¹ • (Z + Zᴴ)))

/-- **The lowest `U(n)`-type of a Langlands quotient.** Let `(ρ, π)` be an irreducible
`(𝔤𝔩_n(ℂ), U(n))`-module and `d : Fin n → ComplexCharacterData` characters
`z ↦ (z/|z|)^{l_i} |z|^{2 t_i}` in the Langlands order, `Re t_1 ≥ ⋯ ≥ Re t_n`. If some nonzero
intertwining map from the `U(n)`-finite functions of the standard module of `d` to `V` exists,
then for every permutation `τ` making `p ↦ l_{τ p}` decrease, `V` contains a highest weight
vector of weight `(l_{τ 0}, …, l_{τ (n-1)})` for the complexified action
`complexCompactAction π` of `𝔲(n)`: a nonzero `v` with `E_pq v = 0` for `p < q` and
`E_pp v = l_{τ p} v`. -/
def ComplexLanglandsLowestKTypeStatement : Prop :=
  ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V),
    IsComplexGKModule n ρ π → IsIrreducibleGKModule ρ π →
    ∀ d : Fin n → ComplexCharacterData, IsComplexLanglandsOrdered (List.ofFn d) →
    ∀ A : kFiniteFunctions (complexStandardModule n (List.ofFn d)) (unitaryCompact ℂ n) →ₗ[ℂ] V,
      A ≠ 0 → IsComplexStandardIntertwining n ρ π (List.ofFn d) A →
      ∀ τ : Equiv.Perm (Fin n), Antitone (fun p => (d (τ p)).weight) →
        ∃ v : V, GLPRV.IsHighestWeightVector (complexCompactAction π)
          (fun p => ((d (τ p)).weight : ℂ)) v

end Langlands.Archimedean
