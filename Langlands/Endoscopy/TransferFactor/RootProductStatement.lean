import Langlands.Endoscopy.TransferFactor.GlobalRoots
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! # The root terms in Langlands–Shelstad, Theorem 6.4.A -/

noncomputable section
open Langlands.Global
namespace Langlands.Endoscopy.TransferFactor.Global

universe u w

/-- A product with only finitely many nonidentity factors. -/
def HasFiniteProduct {ι M : Type*} [CommMonoid M] (f : ι → M) (z : M) : Prop :=
  f.HasFiniteMulSupport ∧ ∏ᶠ v, f v = z

/-- The absolute value given by the norm on the completion, before the complex-place power. -/
def completionAbs (F : Type u) [Field F] [NumberField F] :
    (v : Places F) → AbsoluteValue (Completion F v) ℝ
  | .inl v => NormedField.toAbsoluteValue (InfiniteCompletion F v)
  | .inr v => NormedField.toAbsoluteValue (FiniteCompletion F v)

/-- The normalized absolute value is the square of the ordinary modulus at a complex place. -/
def placePower {F : Type u} [Field F] [NumberField F] : Places F → ℕ
  | .inl v => v.mult
  | .inr _ => 1

/-- LS §2.3.5 and Theorem 6.4.A for `Δ_II` and `Δ_IV`. The local lattice is
identified with the global one by the chosen prolongation of each place. -/
def RootProductStatement : Prop :=
  ∀ (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] (b : ∀ v, Above F L v)
    (X : Type w) [AddCommGroup X] (ρ : Representation ℤ (L ≃ₐ[F] L) X)
    (R RH : Finset X) (γ : Multiplicative X →* Lˣ) (a : X → Lˣ)
    (χ : X → Ideles L → ℂˣ) (χv : ∀ v, X → (Completion L (b v).place)ˣ → ℂˣ),
    IsGaloisRootSet ρ R → IsGaloisRootSet ρ RH → RH ⊆ R →
    IsRationalPoint ρ γ → (∀ α ∈ R, rootValue γ α ≠ 1) →
    IsGlobalADatum ρ R a → IsGlobalChiDatum ρ R χ → IsChiLocalization ρ b R χ χv →
    (∀ v,
      letI := (b v).base
      IsADatum (localAction ρ (b v)) R (localA (b v) a) ∧
      IsRationalPoint (localAction ρ (b v)) (localPoint (b v) γ)) ∧
    HasFiniteProduct (fun v =>
      letI := (b v).base
      deltaII (localAction ρ (b v)) R RH (localA (b v) a) (χv v) (localPoint (b v) γ)) 1 ∧
    HasFiniteProduct (fun v =>
      letI := (b v).base
      deltaIV (completionAbs F v) R RH (localPoint (b v) γ) ^ placePower v) 1

end Langlands.Endoscopy.TransferFactor.Global
