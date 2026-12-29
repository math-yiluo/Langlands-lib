import Langlands.GroupScheme.KottwitzSignProductFormulaStatement
import Langlands.KTheory.NumberFieldHilbertSymbol
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # A finite-place comparison between the rank sign and quadratic Hilbert symbols -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped Classical

universe u

namespace Langlands.GroupScheme

open scoped Lie.FieldLie

/-- A diagonal for the Killing form in a basis of the full Lie algebra. The diagonal
may have zero entries, in particular in the presence of a positive-dimensional centre. -/
def IsKillingDiagonal {K : Type u} [Field K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] {n : ℕ} (a : Fin n → K) : Prop :=
  let V := Additive (lieKernel G K)
  let B := killingForm K V
  ∃ e : Module.Basis (Fin n) K V, B.IsOrthoᵢ e ∧ ∀ i, B (e i) (e i) = a i

namespace KottwitzHilbert

variable {F : Type u} [Field F]

/-- Negate the coefficient so a positive line contributes a negative entry at a real
place. Replace a radical line by the neutral input for Hilbert symbols. -/
def coefficient (x : F) : Fˣ := if hx : x = 0 then 1 else Units.mk0 (-x) (neg_ne_zero.mpr hx)

/-- The product over the unordered pairs of a diagonal. -/
def hasse {n : ℕ} (h : Fˣ → Fˣ → ℤˣ) (a : Fin n → F) : ℤˣ :=
  ∏ i, ∏ j, if i < j then h (coefficient (a i)) (coefficient (a j)) else 1

/-- The relative Hasse sign, including a determinant correction. The first diagonal
belongs to the quasi-split form, the second to the group being compared. -/
def relative {m n : ℕ} (h : Fˣ → Fˣ → ℤˣ) (a : Fin m → F) (b : Fin n → F) : ℤˣ :=
  hasse h a * hasse h b * (∏ i, ∏ j, h (coefficient (a i)) (coefficient (b j))) *
    ∏ j, h (coefficient (b j)) (coefficient (b j))

/-- Quadratic roots of unity are read as signs. -/
def sign (z : rootsOfUnity 2 F) : ℤˣ := if z = 1 then 1 else -1

variable [NumberField F]

theorem twoRoots (F : Type u) [Field F] [NumberField F] : (primitiveRoots 2 F).Nonempty :=
  ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩

/-- The quadratic Hilbert symbol of two global units at a finite place. -/
def finite (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) : ℤˣ :=
  sign (KTheory.finiteHilbertSymbol (twoRoots F) v a b)

end KottwitzHilbert

/-- Finite-place formula for the rank sign using any two local Killing diagonals
whose entries are images of elements of the ground number field. -/
def KottwitzRankSignHilbertStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (G : GroupScheme (Spec (CommRingCat.of (v.adicCompletion F))))
    [IsAffineHom G.X.hom] (_ : IsConnectedReductive G)
    (q : QuasiSplitInnerForm G) [IsAffineHom q.model.X.hom]
    {m n : ℕ} (a : Fin m → F) (b : Fin n → F),
    IsKillingDiagonal q.model (algebraMap F (v.adicCompletion F) ∘ a) →
    IsKillingDiagonal G (algebraMap F (v.adicCompletion F) ∘ b) →
    kottwitzRankSign q = KottwitzHilbert.relative (KottwitzHilbert.finite v) a b

end Langlands.GroupScheme
