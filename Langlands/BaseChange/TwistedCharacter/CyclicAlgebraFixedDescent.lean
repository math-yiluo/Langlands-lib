import Langlands.Algebra.BrauerCorestriction.GaloisDescent
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.TwistedCharacter.SemisimpleSlice

/-! # Galois descent for a cyclic semilinear algebra automorphism -/

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange

open Langlands.GaloisDescent

variable {F E A : Type*} [Field F] [Field E] [Algebra F E]
  [Ring A] [Algebra F A] [Algebra E A] [IsScalarTower F E A]
  {σ : E ≃ₐ[F] E} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
  (α : A ≃ₐ[F] A) (hα : α ^ l = 1)

include hσ hα in
omit [Algebra E A] [IsScalarTower F E A] in
private theorem actionPow_eq_of_coeffPow_eq {i j : ℕ} (h : σ ^ i = σ ^ j) : α ^ i = α ^ j := by
  have hi := pow_eq_pow_iff_modEq.mp h
  rw [hσ.2.2.2.1] at hi
  exact pow_eq_pow_of_modEq hi hα

variable (hsemi : ∀ (r : E) (x : A), α (r • x) = σ r • α x)

include hsemi in
omit [IsScalarTower F E A] in
private theorem actionPow_smul (i : ℕ) (r : E) (x : A) :
    (α ^ i) (r • x) = (σ ^ i) r • (α ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ' α, pow_succ' σ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hsemi]
    rfl

include hα in
/-- A cyclic semilinear algebra automorphism of period dividing the degree gives
an action of the Galois group. -/
def cyclicSemilinearAlgAction : SemilinearAlgAction F E A := by
  let k := (cyclicEmbeddings hσ).symm
  have hk (g : E ≃ₐ[F] E) : σ ^ (k g : ℕ) = g :=
    (cyclicEmbeddings hσ).apply_symm_apply g
  let a (g : E ≃ₐ[F] E) := α ^ (k g : ℕ)
  exact {
    act := fun g => (a g).toLinearMap.toAddMonoidHom
    one_act := fun x => by
      change (α ^ (k 1 : ℕ)) x = x
      have h := actionPow_eq_of_coeffPow_eq hσ α hα (j := 0)
        ((hk 1).trans (pow_zero σ).symm)
      rw [h, pow_zero]
      rfl
    mul_act := fun g h x => by
      change a (g * h) x = a g (a h x)
      rw [← AlgEquiv.mul_apply]
      have he := actionPow_eq_of_coeffPow_eq hσ α hα (j := (k g : ℕ) + (k h : ℕ)) (by
        rw [hk, pow_add, hk, hk])
      change (α ^ (k (g * h) : ℕ)) x = (α ^ (k g : ℕ) * α ^ (k h : ℕ)) x
      rw [he, pow_add]
    act_smul := fun g r x => by
      change (α ^ (k g : ℕ)) (r • x) = g r • (α ^ (k g : ℕ)) x
      rw [actionPow_smul α hsemi, hk]
    act_one := fun g => map_one (a g)
    act_mul := fun g => map_mul (a g) }

omit [IsScalarTower F E A] in
/-- On every power of the coefficient generator the action is the same power of the
given semilinear automorphism. -/
theorem cyclicSemilinearAlgAction_apply_pow (i : ℕ) (x : A) :
    (cyclicSemilinearAlgAction hσ α hα hsemi).act (σ ^ i) x = (α ^ i) x := by
  let k := (cyclicEmbeddings hσ).symm
  change (α ^ (k (σ ^ i) : ℕ)) x = (α ^ i) x
  have hk : σ ^ (k (σ ^ i) : ℕ) = σ ^ i :=
    (cyclicEmbeddings hσ).apply_symm_apply (σ ^ i)
  rw [actionPow_eq_of_coeffPow_eq hσ α hα hk]

/-- The Galois fixed subalgebra is the fixed algebra for the one semilinear generator. -/
theorem cyclicSemilinearAlgAction_fixedSubalgebra :
    (cyclicSemilinearAlgAction hσ α hα hsemi).fixedSubalgebra = adjointFixedAlgebra α := by
  ext x
  change (∀ g, (cyclicSemilinearAlgAction hσ α hα hsemi).act g x = x) ↔ α x = x
  constructor
  · intro hx
    have h := hx (σ ^ 1)
    rw [cyclicSemilinearAlgAction_apply_pow, pow_one] at h
    exact h
  · intro hx g
    obtain ⟨i, hi⟩ := (cyclicEmbeddings hσ).surjective g
    change σ ^ (i : ℕ) = g at hi
    rw [← hi, cyclicSemilinearAlgAction_apply_pow]
    induction (i : ℕ) with
    | zero => rfl
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]

include hα hsemi in
/-- Scalar extension of the cyclic fixed algebra gives back the original algebra. -/
def cyclicFixedAlgEquiv : E ⊗[F] adjointFixedAlgebra α ≃ₐ[E] A := by
  let : FiniteDimensional F E := hσ.1
  let : IsGalois F E := hσ.isGalois
  let ρ := cyclicSemilinearAlgAction hσ α hα hsemi
  let e := Subalgebra.equivOfEq (adjointFixedAlgebra α) ρ.fixedSubalgebra
    (cyclicSemilinearAlgAction_fixedSubalgebra hσ α hα hsemi).symm
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans ρ.descentAlgEquiv

@[simp] theorem cyclicFixedAlgEquiv_tmul (r : E) (x : adjointFixedAlgebra α) :
    cyclicFixedAlgEquiv hσ α hα hsemi (r ⊗ₜ[F] x) = r • (x : A) := by
  simp [cyclicFixedAlgEquiv]

end Langlands.BaseChange
