import Langlands.Endoscopy.TwistedTransferFactor.FirstVariation

/-! # Pairing the signs on restricted roots and their doubles -/

noncomputable section
open Classical
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor

universe u

section
variable {X : Type u} [AddCommGroup X] (R : Finset X)

/-- The restricted roots of types R1 and R2. -/
def indivisible : Finset X := R.filter (fun x => ¬ IsTypeR3 R x)

/-- On `indivisible R`, this is the type R2 flag. -/
def typeTwo (x : X) : Bool := decide (x + x ∈ R)

/-- The specialness condition (1.3.10) on a family of root values. -/
def IsSpecial {V : Type*} (f : X → V) : Prop := ∀ x ∈ R, x + x ∈ R → f (x + x) = f x

end

/-- When both the dual norms and the ratios of the two choices of a-data
agree at a root and its double, the R2 and R3 signs cancel. -/
def DoubleSignsStatement : Prop :=
  ∀ {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}, IsGaloisRootSet ρ R →
    Set.InjOn (fun x : X => x + x) ↑R → (∀ x ∈ R, x + x ∈ R → ¬ IsTypeR3 R x) →
    IsGaloisRootSet ρ (indivisible R) ∧
    (∀ σ x, typeTwo R (ρ σ x) = typeTwo R x) ∧ (∀ x, typeTwo R (-x) = typeTwo R x) ∧
    ∀ (n : X → ℂˣ) (b : X → Kˣ),
      (∀ σ, ∀ x ∈ R, n (ρ σ x) = n x) →
      (∀ σ, ∀ x ∈ R, b (ρ σ x) = Units.map (σ : K →* K) (b x)) →
      IsSpecial R n → IsSpecial R b →
      (∏ O ∈ (orbits ρ R).filter (fun O => IsSymmetric ρ O.out ∧ n O.out = -1),
        rootSign ρ O.out (b O.out)) =
      ∏ O ∈ (orbits ρ (indivisible R)).filter (fun O => IsSymmetric ρ O.out ∧
        typeTwo R O.out = false ∧ n O.out = -1), rootSign ρ O.out (b O.out)

end Langlands.Endoscopy.TwistedTransferFactor
