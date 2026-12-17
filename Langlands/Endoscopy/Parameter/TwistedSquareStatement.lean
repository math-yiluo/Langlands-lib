import Langlands.Endoscopy.Parameter.ConjugateDuality
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # The twisted square of an invariant pairing

Arthur §1.2 and Mok §2.2. A twisted centralizer element of a conjugate-self-dual
parameter is recorded by a nondegenerate pairing `B` with
`B (ρ (c g) x) (ρ g y) = B x y`. Its twisted square is the operator `S` with
`B (S x) y = B y (ρ d x)`. The eigenspaces of `S` determine the twisted endoscopic
datum. Eigenvalue `±1` gives a classical factor of that parity, and a pair of
eigenvalues `λ, λ⁻¹ ≠ ±1` gives a general linear factor.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Matrix Module

universe u

/-- The twisted square `S` of an invariant pairing `B` exists and is unique. It
commutes with the parameter and preserves `B`. Eigenspaces for eigenvalues `a, b`
with `a * b ≠ 1` are orthogonal, and on the `ε`-eigenspace the pairing has parity
`ε`. The pairing has parity `ε = ±1` exactly when `S = ε`. When `S` is semisimple,
`B` pairs the `a`-eigenspace nondegenerately with the `a⁻¹`-eigenspace. -/
def TwistedSquareStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (D : ConjugationData Γ) (N : ℕ) (ρ : Γ →* GL (Fin N) ℂ)
    (B : LinearMap.BilinForm ℂ (Fin N → ℂ)), IsInvariantPairing D ρ B →
    (∃! S : End ℂ (Fin N → ℂ), ∀ x y, B (S x) y = B y ((ρ D.d).val *ᵥ x)) ∧
    ∀ S : End ℂ (Fin N → ℂ), (∀ x y, B (S x) y = B y ((ρ D.d).val *ᵥ x)) →
      (∀ g x, S ((ρ g).val *ᵥ x) = (ρ g).val *ᵥ S x) ∧
      (∀ x y, B (S x) (S y) = B x y) ∧
      (∀ a b : ℂ, a * b ≠ 1 → ∀ x ∈ Module.End.eigenspace S a,
        ∀ y ∈ Module.End.eigenspace S b, B x y = 0) ∧
      (∀ (ε : ℂ) (x : Fin N → ℂ), x ∈ Module.End.eigenspace S ε →
        ∀ y, B y ((ρ D.d).val *ᵥ x) = ε * B x y) ∧
      (∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
        ((∀ x y, B x y = ε * B y ((ρ D.d).val *ᵥ x)) ↔ S = ε • 1)) ∧
      (Module.End.IsSemisimple S → ∀ (a : ℂ), ∀ x ∈ Module.End.eigenspace S a,
        (∀ y ∈ Module.End.eigenspace S a⁻¹, B x y = 0) → x = 0)

end Langlands.Endoscopy.Parameter
