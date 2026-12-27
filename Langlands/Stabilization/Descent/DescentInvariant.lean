import Langlands.Stabilization.Descent.DescentGerm
import Langlands.Stabilization.Descent.DescentRows

/-! # Invariance of the expression in MW VII.7.2 (1) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer

universe u v w

namespace DescentInvariant

/-- Matching arguments before and after moving a representative and
changing the normalization, at all places in the given set. -/
structure LocalProducts {ι : Type u} (V : Finset ι) (δ δ' t s : ℂˣ) where
  old : ι → DescentGerm.{u}
  new : ι → DescentGerm.{u}
  a : ι → ℂˣ
  a' : ι → ℂˣ
  twisted : ι → ℂˣ
  descended : ι → ℂˣ
  laws : ∀ i ∈ V, (old i).Law (a i) ∧ (new i).Law (a' i) ∧
    (old i).Change (new i) (twisted i) (descended i)
  oldProduct : ∏ i ∈ V, a i = δ
  newProduct : ∏ i ∈ V, a' i = δ'
  twistedProduct : ∏ i ∈ V, twisted i = t
  descendedProduct : ∏ i ∈ V, descended i = s

end DescentInvariant

/-- The transfer constant corrects the change of the transferred function
term by term. This is the replacement step before averaging over `d,u`. -/
def DescentInvariantStatement : Prop :=
  DescentGermStatement.{u} → DescentRowsStatement.{v,w} →
  ∀ {ι J : Type u} [Fintype J] (V : Finset ι)
    {A C B : Tests.{v,w}} {M : Matching A B} {N : Matching C B} (R : DescentRows M N)
    (T : A.Q →ₗ[ℂ] B.Q) (T₀ : C.Q →ₗ[ℂ] B.Q),
    M.IsTransfer T → N.IsTransfer T₀ → N.Determines →
    ∀ (f : A.Test) (f₀ : C.Test) (c i g : ℂˣ) (δ δ' : J → ℂˣ),
      R.Laws f f₀ c i g →
      (∀ j, Nonempty (DescentInvariant.LocalProducts V (δ j) (δ' j) g (c * i⁻¹))) →
      let y := T (A.classOf f)
      let y₀ := T₀ (C.classOf f₀)
      (∀ j, δ' j * (c * i⁻¹ * g⁻¹) = δ j ∧ (δ j : ℂ) • y₀ = (δ' j : ℂ) • y) ∧
      (∑ j, (δ j : ℂ)) • y₀ = (∑ j, (δ' j : ℂ)) • y ∧
      ∀ ω : ℂˣ, (∀ j, δ' j = ω) → (∑ j, (δ j : ℂ)) • y₀ = (Nat.card J : ℂ) • ((ω : ℂ) • y)

end Langlands.Stabilization.Descent
