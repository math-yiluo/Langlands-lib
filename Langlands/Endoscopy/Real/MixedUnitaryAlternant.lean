import Langlands.Endoscopy.GLTwist
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.GroupTheory.Perm.Sign

/-! # Compact chart and weights for a product of two real unitary groups -/

noncomputable section
namespace Langlands.Endoscopy.Real.MixedUnitary
open Shimura.KottwitzDual
open scoped Matrix ComplexConjugate Classical

variable {n a b : ℕ}

def Regular (z : Fin n → ℂ) : Prop :=
  (∀ i, ‖z i‖ = 1) ∧ Function.Injective (fun i => z i ^ 2)

def alternant (m : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  (Matrix.of fun i j => z i ^ m j).det

def twiceR (n : ℕ) (i : Fin n) : ℤ := 2 * ((n : ℤ) - 1 - i.val)

def twiceRho (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * i.val

def phase (m : Fin n → ℤ) : ℂ :=
  (-Complex.I) ^ (∑ i, twiceRho n i * m i)

def closed (m : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  phase m * (∏ i, z i) ^ (n - 1) * alternant m z / alternant (twiceR n) z

/-- Twice the Harish-Chandra weights, before the embedding twist. -/
def Discrete (l : Fin n → ℤ) : Prop :=
  0 < n ∧ StrictAnti l ∧ ∀ i, Even (l i - ((n : ℤ) - 1))

/-- Embedding exponents `e` and `f`, with opposite image parities. -/
structure Datum (a b : ℕ) where
  l : Fin a → ℤ
  h : Fin b → ℤ
  e : ℤ
  f : ℤ
  left : Discrete l
  right : Discrete h
  mixed : Odd ((a : ℤ) - 1 + e - ((b : ℤ) - 1 + f))

def Datum.weights (d : Datum a b) : Fin (a + b) → ℤ :=
  Fin.append (fun i => d.l i + d.e) (fun j => d.h j + d.f)

def Datum.Ordered (d : Datum a b) (m : Fin (a + b) → ℤ) : Prop :=
  StrictAnti m ∧ ∃ w : Equiv.Perm (Fin (a + b)), m = d.weights ∘ w

def fstBlock {X : Type} (a b : ℕ) (x : Fin (a + b) → X) (i : Fin a) : X := x (i.castAdd b)

def sndBlock {X : Type} (a b : ℕ) (x : Fin (a + b) → X) (j : Fin b) : X := x (j.natAdd a)

/-- The values of a shuffle list the source indices in endoscopic order. -/
abbrev Shuffle (a b : ℕ) := {w : Equiv.Perm (Fin (a + b)) //
  StrictMono (fstBlock a b w) ∧ StrictMono (sndBlock a b w)}

def normTuple (z : Fin n → ℂ) (i : Fin n) : ℂ := (-1 : ℂ) ^ (n - 1) * z i ^ 2

def theta (n : ℕ) := glTwist Complex.conjAe n (by ext z; exact star_star z)

def chart (k : GeneralLinear n ℂ) : GeneralLinear n ℂ := k * (signedAntidiagonalUnit n ℂ)⁻¹

def square (δ : GeneralLinear n ℂ) : GeneralLinear n ℂ := δ * theta n δ

def diagonalizes (x : GeneralLinear n ℂ) (z : Fin n → ℂ) : Prop :=
  ∃ g : GeneralLinear n ℂ, (g⁻¹ * x * g).val = Matrix.diagonal z

/-- A compact representative in a given real twisted orbit. -/
def Represents (δ : GeneralLinear n ℂ) (z : Fin n → ℂ) : Prop :=
  ∃ g k : GeneralLinear n ℂ, k.val = Matrix.diagonal z ∧ g⁻¹ * δ * theta n g = chart k

def signed (s : Fin n → Bool) (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  if s i then -z i else z i

/-- Equality of complex classes in one endoscopic factor. -/
def Same (x y : Fin n → ℂ) : Prop :=
  ∃ g : GeneralLinear n ℂ, g.val * Matrix.diagonal x = Matrix.diagonal y * g.val

/-- Norm, real orbits, twisted centralizer and stable endoscopic assignments. -/
def CompactChartStatement : Prop :=
  (∀ (n : ℕ) (k : GeneralLinear n ℂ), k.valᴴ * k.val = 1 →
    (square (chart k)).val = ((-1 : ℂ) ^ (n - 1)) • (k.val ^ 2)) ∧
  (∀ (n : ℕ) (z : Fin n → ℂ), Regular z → ∀ δ : GeneralLinear n ℂ,
    diagonalizes (square δ) (normTuple z) ↔ ∃! s, Represents δ (signed s z)) ∧
  (∀ (n : ℕ) (z : Fin n → ℂ), Regular z → ∀ k g : GeneralLinear n ℂ,
    k.val = Matrix.diagonal z → (g⁻¹ * chart k * theta n g = chart k ↔
      ∃ t : Fin n → ℂ, (∀ i, ‖t i‖ = 1) ∧ g.val = Matrix.diagonal t)) ∧
  (∀ (a b : ℕ) (z : Fin (a + b) → ℂ), Regular z → ∀ (x : Fin a → ℂ) (y : Fin b → ℂ),
    Same (Fin.append x y) (normTuple z) ↔ ∃! w : Shuffle a b,
      Same x (fstBlock a b (normTuple z ∘ w.val)) ∧
      Same y (sndBlock a b (normTuple z ∘ w.val)))

end Langlands.Endoscopy.Real.MixedUnitary
