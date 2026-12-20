import Langlands.Endoscopy.ArthurGamma
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Zeta quotients in the almost supercuspidal calculation

AGIKMS, §7.3, pp. 126–128. We record a unitary spectral class by `z = q^(-μ)` and a
half-integral weight by its double `a`. The length `d` is `2β + 1`.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open LocalFactor
open scoped Classical

/-- The factor `f` of Lemma 7.3.1 after writing the zeta functions as reciprocals.
Only its punctured germ is used. -/
def zetaTerm (q : ℝ) (z : ℂ) (a : ℤ) (d : ℕ) (s : ℂ) : ℂ :=
  let R := (Real.sqrt q : ℂ)
  let A := R ^ a
  let B := R ^ (d - 1)
  let T := Complex.exp (-s * Real.log q)
  (-A / (R * z * T)) ^ (d - 1) * (1 - z * T * (B / A)) / (1 - z * T * (A / B))

/-- Product over the `n` weights of the exchanged GL block and the spectral multiset `X`
of one tensor of Weil representations. -/
def zetaBlock (q : ℝ) (X : Multiset ℂ) (n d : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range n, (X.map fun z => zetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d s).prod

/-- The contribution of a single trivial spectral class for lengths `n` and `d`. -/
def blockSign (n d : ℕ) : ℂ :=
  if (Even n ↔ Even d) ∧ (if Even n then d ≤ n else n < d) then -1 else 1

/-- Lemma 7.3.1 for the lengths needed in §7.3 and the product calculation of p. 128.
The exponent `a * (d - 2)` on `√q` uses the doubled weight. -/
def InitialZetaStatement : Prop :=
  (∀ (q : ℝ) (a : ℤ) (d : ℕ), 1 < q → 0 < d →
    let v := (Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2))
    (∀ z : ℂ, ‖z‖ = 1 → z ≠ z⁻¹ →
      ExtendsAtZero (fun s => zetaTerm q z a d s * zetaTerm q z⁻¹ a d s) (v ^ 2)) ∧
    ExtendsAtZero (zetaTerm q (-1) a d) v ∧
    ExtendsAtZero (zetaTerm q 1 a d)
      ((if a = (d : ℤ) - 1 then (-1 : ℂ) ^ (d - 1) else (-1 : ℂ) ^ d) * v)) ∧
  (∀ (q : ℝ) (X : Multiset ℂ) (n d : ℕ), 1 < q → (∀ z ∈ X, ‖z‖ = 1) →
    X.map (·⁻¹) = X → 0 < n → 0 < d →
    ExtendsAtZero (zetaBlock q X n d) (blockSign n d ^ X.count 1))

end Langlands.Endoscopy.CoTempered
