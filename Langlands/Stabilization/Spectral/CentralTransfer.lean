import Langlands.Endoscopy.SimultaneousTransfer

/-! # Central characters of spectral transfer -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Spectral

universe u v w t

/-- Pairs of central points with the same image in the endoscopic center.
The auxiliary coordinate comes first. -/
def centralPairs {Z₁ Z Z' : Type w} [Group Z₁] [Group Z] [Group Z']
    (p : Z₁ →* Z') (r : Z →* Z') : Subgroup (Z₁ × Z) :=
  (p.comp (MonoidHom.fst Z₁ Z)).eqLocus (r.comp (MonoidHom.snd Z₁ Z))

/-- Orbital data for translation by one central pair. `L` acts on the
ambient quotient and `R` on the auxiliary stable quotient. The translated
row may use the translated representatives, independently of the choice of
representatives made in `m`. -/
structure CentralRow {A B : Tests.{u,v}} (m : Matching A B) (L : Module.End ℂ A.Q)
    (R : Module.End ℂ B.Q) (a : ℂˣ) where
  shift : m.regular ≃ m.regular
  point : m.regular → A.Index → A.Index
  weight : m.regular → A.Index → ℂ
  aux_eval : ∀ j y, B.eval (shift j).val (R y) = B.eval j.val y
  ambient_eval : ∀ j i, i ∈ (m.coeff j).support → ∀ x, A.eval (point j i) (L x) = A.eval i x
  shifted_row : ∀ j x, Finsupp.linearCombination ℂ A.eval (m.coeff (shift j)) x =
    ∑ i ∈ (m.coeff j).support, weight j i * A.eval (point j i) x
  factor : ∀ j i, i ∈ (m.coeff j).support → weight j i = (↑a : ℂ)⁻¹ * m.coeff j i

/-- Central character compatibility in the orbital quotients, and splitting
of a finite stable character sum into stable central eigenspaces. -/
def CentralTransferStatement : Prop :=
  (∀ {Z₁ Z Z' : Type w} [Group Z₁] [Group Z] [Group Z']
    (p : Z₁ →* Z') (r : Z →* Z') (_ : Function.Surjective p)
    (lam : centralPairs p r →* ℂˣ) (χ : Z₁ →* ℂˣ)
    (_ : ∀ z : centralPairs p r, z.val.2 = 1 → χ z.val.1 = lam z),
    ∃! μ : Z →* ℂˣ, (∀ z : centralPairs p r, μ z.val.2 = (lam z)⁻¹ * χ z.val.1) ∧
      ∀ {A B : Tests.{u,v}} (m : Matching A B) (_ : m.Determines)
        (T : A.Q →ₗ[ℂ] B.Q) (_ : m.IsTransfer T)
        (L : Z → Module.End ℂ A.Q) (R : Z₁ → Module.End ℂ B.Q)
        (_ : ∀ z : centralPairs p r, CentralRow m (L z.val.2) (R z.val.1) (lam z))
        (π : B.Q →ₗ[ℂ] ℂ) (_ : ∀ z y, π (R z y) = (χ z : ℂ) * π y),
        ∀ z x, π (T (L z x)) = (μ z : ℂ) * π (T x)) ∧
  (∀ {Z₁ : Type w} [Group Z₁] {ι : Type t} [Fintype ι]
    (B : Tests.{u,v}) (R : Z₁ → Module.End ℂ B.Test)
    (_ : ∀ z, Set.MapsTo (R z) B.kernel B.kernel)
    (χ : ι → Z₁ →* ℂˣ) (_ : Function.Injective χ)
    (π : ι → B.Test →ₗ[ℂ] ℂ) (_ : ∀ i z f, π i (R z f) = (χ i z : ℂ) * π i f),
    B.kernel ≤ LinearMap.ker (∑ i, π i) ↔ ∀ i, B.kernel ≤ LinearMap.ker (π i))

end Langlands.Stabilization.Spectral
