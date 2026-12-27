import Langlands.Endoscopy.TwistedTransferFactor.SignedTransport
import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # The Langlands–Shelstad cochain on a system of scaled roots -/

noncomputable section
open Classical
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor

universe u v w z y r

/-- Representatives and transversals for a common set of indices. -/
structure OrbitChoices (U : Type u) (W : Type y) where
  reps : Finset U
  S : U → Finset W
  v₀ : U → W
  v₁ : U → W

namespace OrbitChoices

variable {Γ : Type w} [Group Γ] {W : Type y} [Group W] {U : Type u} [AddCommGroup U]
  {V : Type v} [AddCommGroup V] {Y : Type r} [AddCommGroup Y] (C : OrbitChoices U W)
  (q : W →* Γ) (τ : Representation ℤ Γ V) (pair : V →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- The orbit cochain of a single unscaled norm. Only the character at `x` is used. -/
def unscaled (N : U → V) (ζ : U → W → ℂˣ) (x : U) : W → Multiplicative Y →* ℂˣ :=
  orbitCochain q τ pair (fun _ => ζ x) (N x) (C.S x) (C.v₀ x) (C.v₁ x)

/-- Product of the orbit cochains for the actual image characters and transported choices. -/
def imageProduct (R : Finset U) (N : U → V) (ζ : U → W → ℂˣ) (m : U → ℕ) :
    W → Multiplicative Y →* ℂˣ :=
  let f := scaledRoot N m
  let b := indexBack R m f
  ∏ a ∈ indexImage C.reps m f, orbitCochain q τ pair (ζ ∘ b) a (C.S (b a))
    (C.v₀ (b a)) (C.v₁ (b a))

end OrbitChoices

/-- Each unscaled orbit cochain for a change of χ-data is a cocycle. The product on
any signed system of positive multiples is the product of the corresponding powers. -/
def ScaledCochainStatement : Prop :=
  ∀ {F : Type w} {K : Type z} [Field F] [Field K] [Algebra F K]
    {U : Type u} {V : Type v} {Y : Type r} [AddCommGroup U] [AddCommGroup V] [AddCommGroup Y]
    {ρ : Representation ℤ (K ≃ₐ[F] K) U} {τ : Representation ℤ (K ≃ₐ[F] K) V}
    {R : Finset U} {N : U → V}, SignedIndex ρ τ R (fun _ => 1) N →
    ∀ {W : Type y} [Group W] (q : W →* (K ≃ₐ[F] K)) (η : Representation ℤ (K ≃ₐ[F] K) Y)
      (pair : V →ₗ[ℤ] Y →ₗ[ℤ] ℤ), (∀ σ x y, pair (τ σ x) (η σ y) = pair x y) →
    ∀ (C : OrbitChoices U W), IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ →
    ∀ χ χ', IsWeilChiDatum q ρ R χ → IsWeilChiDatum q ρ R χ' →
      let ζ := fun x w => χ' x w / χ x w
      let c := C.unscaled q τ pair N ζ
      (∀ x ∈ C.reps, IsDualCocycle q η (c x)) ∧
      ∀ m, SignedIndex ρ τ R m (scaledRoot N m) →
        IsDualCocycle q η (C.imageProduct q τ pair R N ζ m) ∧
        C.imageProduct q τ pair R N ζ m = ∏ x ∈ C.reps, (c x) ^ (m x)

end Langlands.Endoscopy.TwistedTransferFactor
