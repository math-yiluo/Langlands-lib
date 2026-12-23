import Langlands.Endoscopy.TransferFactor.DeltaIIITwo
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle

/-! # Multiplicativity of the χ-data embeddings (Langlands–Shelstad §2.6)

For χ-data `χ` and a Γ-splitting `(j, x, s₀)` of a matrix model `grp ⊆ GL_n(ℂ) × W` of an
L-group, the matrix part `c(w) = r_p(w) n(ω_T(σ)) s₀(w)` of a χ-data embedding of LS §2.6
(`IsChiEmbedding`) is multiplicative, so `w ↦ c(w) × w` is a homomorphism `W → ᴸG`. This file
states the result when the simple dual Tits elements of the splitting are unique and satisfy the
braid relations (`DualTits.SimpleLifts`).
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Langlands.Endoscopy.Parameter

universe u v w x y

/-- Langlands–Shelstad §2.6, p. 19: for Weil-side χ-data `χ` on the roots of a finite reduced
root pairing `P` over `ℤ` whose Galois actions `ρX`, `ρY` are compatible with `P`, and for a
Γ-splitting `(j, x, s₀)` of a matrix model `grp` of an L-group (`IsDualSplitting`) whose simple
dual Tits elements are unique and satisfy the braid relations (`DualTits.SimpleLifts`), the
matrix part `c` of every χ-data embedding (`IsChiEmbedding`) is multiplicative:
`c(w w') = c(w) c(w')` for all `w, w' ∈ W`. -/
def ChiEmbeddingMultiplicativeStatement : Prop :=
  ∀ {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
    {ι : Type v} [Fintype ι] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) [P.IsReduced] (b : P.Base) {Γ : Type y} [Group Γ]
    (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)
    (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) (s₀ : W → ComplexGL n),
    IsGaloisRootPairing ρX ρY P → IsDualSplitting grp P b j x s₀ →
    DualTits.SimpleLifts grp b j x →
    ∀ c : W → ComplexGL n, IsChiEmbedding grp P b ρX ρY q χ j x s₀ c →
      ∀ w w' : W, c (w * w') = c w * c w'

end Langlands.Endoscopy.TransferFactor
