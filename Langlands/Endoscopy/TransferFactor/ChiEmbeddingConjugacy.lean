import Langlands.Endoscopy.TransferFactor.ChiChoiceChange

/-! # Conjugacy of the χ-data embeddings for different choices (Langlands–Shelstad §§2.5–2.6)

For fixed χ-data and a fixed Γ-splitting, the matrix parts `c(w) = r_p(w) n(ω_T(σ)) s₀(w)` of
the χ-data embeddings of LS §2.6 depend on the choices `(λ, w_i, v₀, v₁)` of LS (2.5) made in
the construction of `r_p`, and on the Tits representatives `n(ω_T(σ))`. This file states that any
two of them are conjugate by an element of the dual torus, given the change-of-choice result
`ChiChoiceChangeStatement` and the rigidity of dual Tits representatives.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Langlands.Endoscopy.Parameter

universe u v w x y

/-- Rigidity of the dual Tits representatives of a Γ-splitting `(j, x)`: two dual Tits
representatives `n(ω)`, `n(ω')` that act alike on the torus `𝒯 = j(T̂)` by conjugation are equal.
In a dual group the Weyl group acts faithfully on `𝒯`, so `ω = ω'`, and the Tits representative
of `ω` does not depend on the reduced word (Tits; LS §2.1). -/
def IsDualTitsRigid {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
    {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (b : P.Base) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) : Prop :=
  ∀ (ω ω' : P.weylGroup) (m m' : ComplexGL n), IsDualTitsElement grp P b j x ω m →
    IsDualTitsElement grp P b j x ω' m' → (∀ t, m * j t * m⁻¹ = m' * j t * m'⁻¹) → m = m'

/-- Langlands–Shelstad §§2.5–2.6: for fixed Weil-side χ-data `χ`, a fixed Γ-splitting
`(j, x, s₀)` of a matrix model `grp` of an L-group with rigid dual Tits representatives, and
Galois actions compatible with the root pairing `P`, the matrix parts `c`, `c'` of any two χ-data
embeddings (`IsChiEmbedding`, possibly for different choices of LS (2.5) and different Tits
witnesses) are conjugate by an element of the dual torus: `c' w = j h · c w · (j h)⁻¹` for one
`h ∈ T̂` and all `w`. The change of the cochain `r_p` under a change of choices
(`ChiChoiceChangeStatement`, LS §2.5) enters as a hypothesis. -/
def ChiEmbeddingConjugacyStatement : Prop :=
  ChiChoiceChangeStatement.{u, y, v, w, x} →
    ∀ {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
      {ι : Type v} [Fintype ι] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
      (P : RootPairing ι ℤ X Y) (b : P.Base) {Γ : Type y} [Group Γ]
      (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)
      (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
      (x : ι → Multiplicative ℂ →* ComplexGL n) (s₀ : W → ComplexGL n),
      IsGaloisRootPairing ρX ρY P → IsDualSplitting grp P b j x s₀ →
      IsDualTitsRigid grp P b j x →
      ∀ c c' : W → ComplexGL n, IsChiEmbedding grp P b ρX ρY q χ j x s₀ c →
        IsChiEmbedding grp P b ρX ρY q χ j x s₀ c' → ∃ h, ∀ w, c' w = j h * c w * (j h)⁻¹

end Langlands.Endoscopy.TransferFactor
