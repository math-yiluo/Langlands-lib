import Langlands.Endoscopy.TwistedTransferFactor.ScaledCochain
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle

/-! # Langlands–Shelstad embeddings for a scaled norm system -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor Parameter
universe u
set_option maxHeartbeats 1000000

variable {F K W V X Y : Type u} [Field F] [Field K] [Algebra F K] [Group W]
  [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] {n : ℕ}

/-- A matrix model of an L-group realizing one scaled set as its root system.
The last field requires the Weyl twists before any χ-data have been chosen. -/
structure NormModel (q : W →* (K ≃ₐ[F] K)) (τ : Representation ℤ (K ≃ₐ[F] K) X)
    (τY : Representation ℤ (K ≃ₐ[F] K) Y) (L : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    (R : Finset V) (N : V → X) (m : V → ℕ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n) where
  grp : Subgroup (ComplexGL n × W)
  ι : Type u
  [finite : Fintype ι]
  P : RootPairing ι ℤ X Y
  [reduced : P.IsReduced]
  base : P.Base
  x : ι → Multiplicative ℂ →* ComplexGL n
  s : W → ComplexGL n
  pairing : P.toLinearMap = L
  roots : pairingRootFinset P = indexImage R m (scaledRoot N m)
  galois : IsGaloisRootPairing τ τY P
  splitting : IsDualSplitting grp P base j x s
  lifts : DualTits.SimpleLifts grp base j x
  weyl : ∀ w, ∃ ω t, IsGaloisWeylTwist grp P base τY q j x s w ω t

attribute [instance] NormModel.finite NormModel.reduced

namespace NormModel

variable {q : W →* (K ≃ₐ[F] K)} {τ : Representation ℤ (K ≃ₐ[F] K) X}
  {τY : Representation ℤ (K ≃ₐ[F] K) Y} {L : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ}
  {R : Finset V} {N : V → X} {m : V → ℕ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  (M : NormModel q τ τY L R N m j)

/-- The matrix part of any LS embedding for the transported Weil χ-data. -/
def Embeds (χ : V → W → ℂˣ) (c : W → ComplexGL n) : Prop :=
  IsChiEmbedding M.grp M.P M.base τ τY q (χ ∘ indexBack R m (scaledRoot N m)) j M.x M.s c

/-- The matrix part computed with the prescribed common choices, transported to this image. -/
def matrix (C : OrbitChoices V W) (χ : V → W → ℂˣ) (w : W) : ComplexGL n :=
  let f := scaledRoot N m
  let b := indexBack R m f
  j (chiCochain q τ L (indexImage R m f) (χ ∘ b) (basePositive M.P M.base)
    (indexImage C.reps m f) (C.S ∘ b) (C.v₀ ∘ b) (C.v₁ ∘ b) w) *
    (M.weyl w).choose_spec.choose * M.s w

end NormModel

/-- The transported choices give a multiplicative embedding. Changing χ-data
multiplies its matrix part by the scaled orbit product, up to a coboundary for
arbitrary representatives. -/
def ScaledEmbeddingStatement : Prop :=
  ∀ {F K W V X Y : Type u} [Field F] [Field K] [Algebra F K] [Group W]
    [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] {n : ℕ}
    {q : W →* (K ≃ₐ[F] K)} {ρ : Representation ℤ (K ≃ₐ[F] K) V}
    {τ : Representation ℤ (K ≃ₐ[F] K) X} {τY : Representation ℤ (K ≃ₐ[F] K) Y}
    {L : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {R : Finset V} {N : V → X} {m : V → ℕ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} (M : NormModel q τ τY L R N m j),
    SignedIndex ρ τ R m (scaledRoot N m) →
    ∀ (C : OrbitChoices V W), IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ →
    ∀ χ, IsWeilChiDatum q ρ R χ →
    M.Embeds χ (M.matrix C χ) ∧
    (∀ c, M.Embeds χ c → (∀ w, (c w, w) ∈ M.grp) ∧ (∀ w v, c (w * v) = c w * c v) ∧
      ∀ w t, c w * j t * (c w)⁻¹ = j (dualAct q τY w t)) ∧
    ∀ χ', IsWeilChiDatum q ρ R χ' →
      let z := C.imageProduct q τ L R N (fun x w => χ' x w / χ x w) m
      (∀ w, M.matrix C χ' w = j (z w) * M.matrix C χ w) ∧
      ∀ c c', M.Embeds χ c → M.Embeds χ' c' →
        ∃ t, ∀ w, c' w = j (z w * (dualAct q τY w t * t⁻¹)) * c w

end Langlands.Endoscopy.TwistedTransferFactor
