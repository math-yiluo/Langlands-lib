import Langlands.Algebra.AffineJet
import Langlands.Algebra.RootValuation.Coefficients
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Eigenspace coordinates for a twisted Cartan lattice -/

noncomputable section

namespace Langlands.RootValuation

open Module AffineJet

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The vector `basis i` has eigenvalue `ζ` to the negative power `shift i`.
Each shift is represented by its least nonnegative residue. -/
structure TwistedBasis (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ) where
  period_pos : 0 < ℓ
  primitive : IsPrimitiveRoot ζ ℓ
  basis : Basis (Fin n) k V
  shift : Fin n → Fin ℓ
  eigen : ∀ i, basis i ∈ weightSpace w ζ (shift i).val

variable {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

/-- Coefficients in `u` of the sum of `basis i` times `u ^ shift i` times `x i`
evaluated at `t = u ^ ℓ`. -/
def TwistedBasis.expand (E : TwistedBasis w ζ ℓ n) (x : Fin n → PowerSeries k) : ℕ → V :=
  fun j => ∑ i, if (E.shift i).val = j % ℓ then
    PowerSeries.coeff (j / ℓ) (x i) • E.basis i else 0

/-- The power series coordinates give exactly the twisted arcs and compare the
two truncation parameters. -/
def TwistedBasisStatement : Prop :=
  ∀ (k V : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ), 0 < ℓ → IsPrimitiveRoot ζ ℓ →
    w ^ ℓ = 1 → finrank k V = n →
    Nonempty (TwistedBasis w ζ ℓ n) ∧
    ∀ E : TwistedBasis w ζ ℓ n,
      Set.range E.expand = twistedArcs w ζ ∧ Function.Injective E.expand ∧
      ∀ (N : ℕ) (x y : Fin n → PowerSeries k),
        truncate N x = truncate N y ↔ ∀ j < ℓ * N, E.expand x j = E.expand y j

/-- In a representation obtained by reduction of a periodic integral matrix,
the total shift has twice its value equal to the period times the rank defect. -/
def TwistedIndexStatement : Prop :=
  ∀ (k V : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ) (E : TwistedBasis w ζ ℓ n)
    (B : Basis (Fin n) k V) (M : Matrix (Fin n) (Fin n) ℤ), M ^ ℓ = 1 →
    LinearMap.toMatrix B B w.toLinearMap = M.map (Int.castRingHom k) →
    2 * (∑ i, (E.shift i).val) = ℓ * conductor w

end Langlands.RootValuation
