import Langlands.Endoscopy.TransferFactor.Toral
import Langlands.Endoscopy.SimultaneousTransfer.Bifactor

/-! # Change of χ-data on a signed orbit of restricted roots -/

noncomputable section

namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor

universe u v w

/-- The exponent of the norm value in the ratio of opposite root arguments. -/
def normExponent (typeTwo : Bool) (s : ℂˣ) : ℕ :=
  if s = 1 then 0 else if typeTwo then (if s = -1 then 1 else 2) else 1

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X)

/-- Pull back `z` along the map `t ↦ t/τ(t)` on a symmetric orbit.
On two distinct opposite orbits the argument is `z` itself. -/
def IsOrbitLift (α : X) (z t : Kˣ) : Prop :=
  t ∈ rootFieldUnits ρ α ∧ (∀ σ : K ≃ₐ[F] K, ρ σ α = -α → (t : K) = z * σ (t : K)) ∧
    (¬ IsSymmetric ρ α → t = z)

open Classical in
/-- The contribution from the orbit of `α` and its opposite, counted once each. -/
def signedOrbitValue (χ : X → Kˣ → ℂˣ) (α : X) (p m : Kˣ) : ℂˣ :=
  if IsSymmetric ρ α then χ α p else χ α p * χ (-α) m

/-- The change on a signed orbit is the change of character at any lift,
raised to the norm exponent. -/
def ChiOrbitStatement : Prop :=
  ∀ {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    {X : Type w} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    {R : Finset X} {a : X → Kˣ} {χ χ' : X → Kˣ → ℂˣ},
    IsADatum ρ R a → IsChiDatum ρ R χ → IsChiDatum ρ R χ' →
    ∀ {α : X}, α ∈ R → ∀ (z : Kˣ), z ∈ rootFieldUnits ρ α →
    (∀ σ : K ≃ₐ[F] K, ρ σ α = -α → σ (z : K) = (z : K)⁻¹) →
    ∀ (b : Bool) (s : ℂˣ) (hp : SimultaneousTransfer.rootArgument b s z (a α) ≠ 0),
      let p := Units.mk0 _ hp
      let e := normExponent b s
      (∃ t, IsOrbitLift ρ α z t) ∧ p ∈ rootFieldUnits ρ α ∧
      ∃ hm : SimultaneousTransfer.rootArgument b s⁻¹ z⁻¹ (a (-α)) ≠ 0,
        let m := Units.mk0 _ hm
        m ∈ rootFieldUnits ρ α ∧ p = z ^ e * m ∧
        ∀ t, IsOrbitLift ρ α z t →
          signedOrbitValue ρ χ' α p m / signedOrbitValue ρ χ α p m =
            (χ' α t / χ α t) ^ e

end Langlands.Endoscopy.TwistedTransferFactor
