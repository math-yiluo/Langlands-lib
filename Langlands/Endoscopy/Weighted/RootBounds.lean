import Langlands.Endoscopy.Weighted.RegularNormalization
import Langlands.Endoscopy.Weighted.LogGermRigidity
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback
import Mathlib.Data.Nat.Totient

/-! # Large primes and restricted characters for central shifts -/

noncomputable section
open Langlands.CharZeroLocalField Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

/-- The exponential bound of I.6.1 for given absolute rank and dimension.
At rank zero use zero for the maximum over the empty set. -/
def ExponentialBound (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (rank dim : ℕ) : Prop :=
  ∃ e ψ : ℕ, 0 < e ∧ FML.ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ) ∧
    ((rank = 0 ∧ ψ = 0) ∨ IsGreatest {m : ℕ | 0 < m ∧ m.totient ≤ rank} ψ) ∧
    max ψ dim * e + 1 < residueChar F

/-- A nonidentity rational matrix of prime order needs at least the
degree of the prime cyclotomic polynomial. -/
def PrimeOrderDimensionStatement : Prop :=
  ∀ (p n : ℕ), p.Prime → ∀ g : Matrix (Fin n) (Fin n) ℚ, g ^ p = 1 → g ≠ 1 → p - 1 ≤ n

/-- Consequences for the moving quotient of a pinned finite order action. -/
def MovingOrderStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (rank dim : ℕ), ExponentialBound F rank dim →
    ∀ n ≤ dim, ∀ θ : Matrix (Fin n) (Fin n) ℤ, IsOfFinOrder θ →
      0 < orderOf θ ∧ ¬ residueChar F ∣ orderOf θ ∧
      ((1 - θ).det ≠ 0 → residueNormalizedAbsoluteValue F ((1 - θ).det : F) = 1)

variable {I J : Type} [Fintype I] [Fintype J]

/-- Absolute root coordinates and restriction to the split torus. An absolute
simple direction restricts to zero or to the indicated relative direction.
The marks can be chosen separately on each irreducible component. -/
structure RestrictedCharacters (S : Finset (I → ℤ)) (S' : Finset (J → ℤ))
    (D : J → I → ℤ) where
  B : Type
  [roots : Fintype B]
  θ : Equiv.Perm B
  E : Type
  [simple : Fintype E]
  rank : ℕ
  Δ : Fin rank → I → ℤ
  independent : LinearIndependent ℚ (fun j i => (Δ j i : ℚ))
  orbit : E → Option (Fin rank)
  coeff : B → E → ℤ
  mark : B → E → ℕ
  bounds : ∀ β e, (coeff β e).natAbs ≤ mark β e
  orbit_bounds : ∀ β j, (∑ e, if orbit e = some j then mark β e else 0) ≤ 6
  r : B → I → ℤ
  restrict : ∀ β i, r β i = ∑ e, coeff β e * ∑ j, if orbit e = some j then Δ j i else 0
  invariant : ∀ β, r (θ β) = r β
  source : S = (Finset.univ.image r).erase 0
  target : 0 ∉ S'
  lifts : ∀ j, ∃ v : I → ℤ, (∑ i, D j i * v i) ≠ 0 ∧
    ∀ k, k ≠ j → (∑ i, D k i * v i) = 0
  norms : ∀ α ∈ S', ∃ β, pullChar D α = restrictedNorm θ r β ∨
    pullChar D α = 2 • restrictedNorm θ r β

attribute [instance] RestrictedCharacters.roots RestrictedCharacters.simple

/-- The source coordinates, the hypotheses for orbit norm pullback, and
unit exponents including the doubled case. -/
def RestrictedCharacterStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (rank dim : ℕ), ExponentialBound F rank dim →
    5 < residueChar F → ∀ (I J : Type) [Fintype I] [Fintype J] (S : Finset (I → ℤ))
    (S' : Finset (J → ℤ)) (D : J → I → ℤ) (R : RestrictedCharacters S S' D),
    Fintype.card R.B ≤ dim → SmallRootCoordinates S ∧ TwistRoots F S S' D ∧
      ∀ β : R.B, UnitPower F (Function.minimalPeriod R.θ β) ∧
        UnitPower F (2 * Function.minimalPeriod R.θ β)

def RootBoundsStatement : Prop :=
  PrimeOrderDimensionStatement ∧ MovingOrderStatement.{t} ∧ RestrictedCharacterStatement.{t}

end Langlands.Endoscopy.Weighted.Unramified
