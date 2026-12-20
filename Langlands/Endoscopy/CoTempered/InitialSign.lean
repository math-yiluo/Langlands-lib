import Langlands.Endoscopy.CoTempered.InitialZeta
import Langlands.Endoscopy.CoTempered.NeighborSign

/-! # The initial sign comparison for the scalar equation

The finite calculation in AGIKMS §§7.2–7.3, pp. 122–124 and 128–129, on the
blocks of the tempered dual. Length one can have arbitrarily many occurrences.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u v w

variable {W : Type u} [DecidableEq W]

/-- The product on p. 128 after evaluating one zeta quotient for each block. -/
def initialSign (φ₀ : Multiset (W × ℕ)) (b : W) (n : ℕ) : ℂ :=
  (φ₀.map fun x => if x.1 = b then blockSign n x.2 else 1).prod

namespace Setting
variable {S : DerivativeSystem.{u,v} W} (T : Setting.{u,v,w} S)

/-- The largest length over `b` in the full parameter, including the two new blocks. -/
def initialTop : ℕ := (lengths T.φ T.b).max' ⟨T.n, mem_lengths.mpr T.gl_mem⟩

/-- The right side of the first two-case formula for the value at `τ` on p. 124,
with the length-one generator of the intermediate tempered member expressed via `π̂`.
Used only when `n` is odd. -/
def initialResidual (π : T.Summand) : ℂ :=
  -(-1 : ℂ) ^ (T.φ₀.count (T.b, 1) + 2) *
    (if (T.b, 1) ∈ T.φ₀ then S.gen (T.dual π) T.b 1 else S.gen (T.dual π) T.b T.initialTop)

/-- The consequences of positive derivative vanishing used here. The bound on multiplicity
uses the derivative of order one less than full when the full derivative vanishes. -/
def initialBlocks : Prop :=
  ∀ c d, 2 ≤ d → (c, d) ∈ T.φ₀ → T.φ₀.count (c, d) ≤ 1 ∧ S.deriv c d T.σ₀ = none

end Setting

/-- Sign comparison for (⋆). The same-type conclusions include the alternating
character relations and the identification of the odd residual value in Lemma 7.2.2. -/
def InitialSignStatement : Prop :=
  ∀ {W : Type u} [DecidableEq W],
    (∀ (φ₀ : Multiset (W × ℕ)) (b : W) (n : ℕ),
      (∀ d, (b, d) ∈ φ₀ → ¬(Even d ↔ Even n)) → initialSign φ₀ b n = 1) ∧
    (∀ (S : DerivativeSystem.{u,v} W), S.Criterion → ∀ (T : Setting.{u,v,w} S),
      T.Inputs → T.initialBlocks →
      (∀ c d, 2 < d → (c, d) ∈ T.φ₀ →
        (c, d - 2) ∈ T.φ₀ ∧ T.p₀ c d = -T.p₀ c (d - 2)) ∧
      (∀ c, (c, 2) ∈ T.φ₀ → T.p₀ c 2 = -1) ∧
      ∀ π, T.IsHNT π →
        (¬Even T.n → T.initialResidual π = T.p π T.b T.initialTop) ∧
        initialSign T.φ₀ T.b T.n =
          if Even T.n then T.p π T.b T.n else T.p π T.b T.n / T.initialResidual π)

end Langlands.Endoscopy.CoTempered
