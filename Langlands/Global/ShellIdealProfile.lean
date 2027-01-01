import Langlands.Global.EulerIdealProfile
import Langlands.Global.ValuationShell
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Ideal expansions of products of valuation functions -/

noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors Classical

namespace Langlands.Global.IdealCount

universe u

/-- The coordinates in a finite collection of primes, tagged by the field. -/
abbrev PrimeBlock {ι : Type} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (p : ∀ i, Finset (HeightOneSpectrum (𝓞 (K i)))) := Σ i, ↥(p i)

/-- Reciprocals of the residue field sizes in a block. -/
def primeWeight {ι : Type} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (p : ∀ i, Finset (HeightOneSpectrum (𝓞 (K i)))) (w : PrimeBlock p) : ℝ :=
  (Ideal.absNorm w.2.val.asIdeal : ℝ)⁻¹

/-- Orders of a tuple at the primes in a block, truncated below at zero.
The truncation has no effect on integral tuples. -/
def primeOrders {ι : Type} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (p : ∀ i, Finset (HeightOneSpectrum (𝓞 (K i)))) (t : ∀ i, (K i)ˣ) (w : PrimeBlock p) : ℕ :=
  (-WithZero.log (w.2.val.valuation (K w.1) (t w.1).val)).toNat

/-- An integrable family of functions on disjoint prime blocks with summable
absolute deviations from one gives a common ideal expansion for the product
of the functions and the product of their integrals. -/
def ShellIdealProfileStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {V : Type u} (p : V → ∀ i, Finset (HeightOneSpectrum (𝓞 (K i))))
    (H : ∀ v, (PrimeBlock (p v) → ℕ) → ℝ) (m : V → ℝ),
    (∀ v w, v ≠ w → ∀ i, Disjoint (p v i) (p w i)) →
    (∃ B : ℕ, ∀ v, Fintype.card (PrimeBlock (p v)) ≤ B) →
    (∀ v, HasSum (fun b => H v b * shellMass (primeWeight (p v)) b) (m v)) →
    Summable (fun v => ∑' b, ‖(H v b - 1) * shellMass (primeWeight (p v)) b‖) →
    ∃ (α : Type u) (I : α → ∀ i, (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ) (c : α → ℝ),
      HasSum (fun a => c a * ∏ i, mass (I a i)) (∏' v, m v) ∧
      ∀ t : ∀ i, (K i)ˣ, idealProfile I c t =
        if inBox (fun i => (⊤ : Ideal (𝓞 (K i)))) t then
          ∏' v, H v (primeOrders (p v) t)
        else 0

end Langlands.Global.IdealCount
