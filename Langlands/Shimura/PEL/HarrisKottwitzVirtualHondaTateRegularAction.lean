import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # The joint centralizer on a power with a regular action -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- Write the left regular action in a right field basis and apply an
embedding to the entries. The field acts diagonally and is the joint
centralizer of the left action and the diagonal generator. -/
def VirtualRegularActionStatement {K M A R : Type}
    [Field K] [Field M] [Ring A] [Ring R] [Algebra K M] [Algebra K A]
    (j : M →ₐ[K] A) (g : M) (ρ : M →+* R) [Module M A]
    {m : ℕ} (b : Module.Basis (Fin m) M A) : Prop :=
  (∀ t : M, ∀ x : A, t • x = x * j t) →
  (∀ x : A, Commute x (j g) → ∃ d : ℕ, ∃ c : Fin d → K, x = ∑ i, c i • (j g) ^ (i : ℕ)) →
  Function.Injective ρ → (∀ f : R, f ∈ ρ.range ↔ ∀ a, Commute (ρ a) f) →
  let δ := (Matrix.scalar (Fin m)).comp ρ
  ∃ L : A →+* Matrix (Fin m) (Fin m) R,
    (∀ a i k, L a i k = ρ (b.repr (a * b k) i)) ∧
    (∀ t : K, L (algebraMap K A t) = δ (algebraMap K M t)) ∧
    (∀ a t, Commute (δ t) (L a)) ∧
    ∀ f, f ∈ δ.range ↔ Commute (δ g) f ∧ ∀ a, Commute (L a) f

end Langlands.Shimura.PEL.KottwitzPointCount
