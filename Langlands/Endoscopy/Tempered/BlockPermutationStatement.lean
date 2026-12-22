import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement
import Langlands.Representation.Tensor.ProductFunctionals
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Whittaker.Transport

/-! # Whittaker normalization for permutations of distinct inducing factors -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped TensorProduct
open FiniteTensor Whittaker

universe i g v

/-- Fixedness of the whole class under a permutation with local twists gives
normalized maps between the factors. Their tensor product is characterized by
the product functional and preserves every functional with the slot characters. -/
def BlockPermutationStatement : Prop :=
  ∀ {I : Type i} [Fintype I] [DecidableEq I] {G : I → Type g} [∀ j, Group (G j)]
    {V : I → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ (G j) (V j)) (N : ∀ j, Subgroup (G j))
    (χ : ∀ j, N j →* ℂˣ) (ℓ : ∀ j, functionals (N j) (χ j) (ρ j)),
    (∀ j, (ρ j).IsIrreducible) →
    (∀ j, Module.finrank ℂ (functionals (N j) (χ j) (ρ j)) = 1) →
    (∀ j, (ℓ j).val ≠ 0) →
    let Ω := productFunctional (fun j => (ℓ j).val)
    let R := external ρ
    R.IsIrreducible ∧ Ω ≠ 0 ∧
    ∀ (η : (∀ j, G j) ≃* (∀ j, G j)) (σ : Equiv.Perm I) (θ : ∀ j, G (σ j) ≃* G j),
      (∀ g j, η g j = θ j (g (σ j))) →
      (∀ j (u : N (σ j)), ∃ w : N j, w.val = θ j u.val ∧ χ j w = χ (σ j) u) →
      Nonempty (Extension η R) →
      ∃ A : Extension η R, Ω.comp A.toLinearMap = Ω ∧
        (∀ A' : Extension η R, Ω.comp A'.toLinearMap = Ω → A' = A) ∧
        (∀ F : Module.Dual ℂ (⨂[ℂ] j, V j),
          (∀ j (n : N j) x, F (R (Pi.mulSingle j n.val) x) = (χ j n : ℂ) * F x) →
          F.comp A.toLinearMap = F) ∧
        (∃ T : ∀ j, (ρ (σ j)).Equiv ((ρ j).comp (θ j).toMonoidHom),
          (∀ j, (ℓ j).val.comp (T j).toLinearMap = (ℓ (σ j)).val) ∧
          ∀ x : ∀ j, V j, A (⨂ₜ[ℂ] j, x j) = ⨂ₜ[ℂ] j, T j (x (σ j))) ∧
        ∀ (δ : (∀ j, G j) ≃* (∀ j, G j)) (B : Extension δ R)
          (C : Extension (η.trans δ) R),
          Ω.comp B.toLinearMap = Ω → Ω.comp C.toLinearMap = Ω → ∀ z, C z = B (A z)

end Langlands.Endoscopy.Tempered
