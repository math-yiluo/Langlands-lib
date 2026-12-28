import Langlands.Endoscopy.TwistedTransferFactor.ScaledEmbedding

/-! # Mapping a scaled embedding into a common group over the Weil group -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor Parameter
universe u v

namespace NormModel

variable {F K W V X Y : Type u} [Field F] [Field K] [Algebra F K] [Group W]
  [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] {n : ℕ}
  {q : W →* (K ≃ₐ[F] K)} {τ : Representation ℤ (K ≃ₐ[F] K) X}
  {τY : Representation ℤ (K ≃ₐ[F] K) Y} {L : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ}
  {R : Finset V} {N : V → X} {m : V → ℕ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  (M : NormModel q τ τY L R N m j) {A : Type v} [Group A]

/-- An L-map over W with specified restriction to the torus. -/
structure InAmbient (π : A →* W) (i : (Multiplicative Y →* ℂˣ) →* A) where
  map : M.grp →* A
  projection : ∀ g, π (map g) = g.val.2
  torus : ∀ t, map ⟨(j t, 1), M.splitting.torus_mem t⟩ = i t

variable {π : A →* W} {i : (Multiplicative Y →* ℂˣ) →* A} {M}

/-- The section obtained from an LS representative after mapping to the ambient group. -/
def InAmbient.Represents (E : M.InAmbient π i) (χ : V → W → ℂˣ) (b : W →* A) : Prop :=
  ∃ c, M.Embeds χ c ∧ ∃ h : ∀ w, (c w, w) ∈ M.grp,
    ∀ w, b w = E.map ⟨(c w, w), h w⟩

end NormModel

/-- Existence, torus action and change of mapped representatives. -/
def MappedEmbeddingStatement : Prop :=
  ∀ {F K W V X Y : Type u} [Field F] [Field K] [Algebra F K] [Group W]
    [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] {n : ℕ}
    {q : W →* (K ≃ₐ[F] K)} {ρ : Representation ℤ (K ≃ₐ[F] K) V}
    {τ : Representation ℤ (K ≃ₐ[F] K) X} {τY : Representation ℤ (K ≃ₐ[F] K) Y}
    {L : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {R : Finset V} {N : V → X} {m : V → ℕ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {M : NormModel q τ τY L R N m j}
    {A : Type v} [Group A] {π : A →* W} {i : (Multiplicative Y →* ℂˣ) →* A}
    (E : M.InAmbient π i), SignedIndex ρ τ R m (scaledRoot N m) →
    ∀ (C : OrbitChoices V W), IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ →
    ∀ χ, IsWeilChiDatum q ρ R χ →
    (∃ b, E.Represents χ b) ∧ ∀ b, E.Represents χ b →
      (∀ w, π (b w) = w) ∧ (∀ w t, b w * i t * (b w)⁻¹ = i (dualAct q τY w t)) ∧
      ∀ χ', IsWeilChiDatum q ρ R χ' → ∀ b', E.Represents χ' b' →
        let z := C.imageProduct q τ L R N (fun x w => χ' x w / χ x w) m
        ∃ t, ∀ w, b' w = i (z w * (dualAct q τY w t * t⁻¹)) * b w

end Langlands.Endoscopy.TwistedTransferFactor
