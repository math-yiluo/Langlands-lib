import Langlands.Endoscopy.CoTempered.InitialSegments
import Langlands.Endoscopy.CoTempered.InitialZeta
import Langlands.Endoscopy.Parameter.BlockGamma

/-! # The monodromy products of the initial case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Filter
open scoped _root_.Topology

universe u

/-- The monodromy product for a single twisted block with doubled twist `c`
after tensoring with the `n` weights of the GL factor. -/
def initialBlock (q : ℝ) (X : Multiset ℂ) (n : ℕ) (c : ℤ) (d : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range n, (X.map fun z => blockTerm q
    (z * (Real.sqrt q : ℂ) ^ (-(2 * (i : ℤ) + 1 - (n : ℤ) + c))) d s).prod

/-- The monodromy product for the string of twists obtained by exchanging the
two special linear factors of an untwisted block. -/
def initialString (q : ℝ) (X : Multiset ℂ) (n d : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range n, (X.map fun z =>
    ∏ j ∈ Finset.range d, blockTerm q
      (z * (Real.sqrt q : ℂ) ^
        (-(2 * (i : ℤ) + 1 - (n : ℤ) + (2 * (j : ℤ) + 1 - (d : ℤ))))) 1 s).prod

variable {W : Type u}

/-- Product for the associated parameter of the exchanged multiset. -/
def initialNumerator (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ) (φ : Multiset (W × ℕ)) (s : ℂ) : ℂ :=
  (φ.map fun t => initialString q (Z t.1) n t.2 s).prod

/-- Product for the parameter obtained from the standard module. -/
def initialDenominator (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ)
    (Δ : Multiset (W × ℤ × ℕ)) (s : ℂ) : ℂ :=
  (Δ.map fun t => initialBlock q (Z t.1) n t.2.1 t.2.2 s).prod

/-- The shifted pairs preserve the denominator. On a punctured neighborhood
the full quotient is the product of the reflected zeta quotients. -/
def InitialMonodromyStatement : Prop :=
  ∀ {W : Type u} [DecidableEq W] (φ : Multiset (W × ℕ)) (A : Finset W)
    (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ), 1 < q →
    (∀ b d, (b, 1) ∈ φ → (b, d) ∈ φ → Odd d) → A ⊆ initialEven φ →
    (∀ t ∈ φ, 0 < t.2 ∧ ∀ z ∈ Z t.1, z ≠ 0) →
    (∀ s, initialDenominator q Z n (initialTwists φ A) s =
      initialDenominator q Z n (φ.map zeroTwist) s) ∧
    ∀ᶠ s : ℂ in 𝓝[≠] 0, initialDenominator q Z n (initialTwists φ A) s ≠ 0 ∧
      initialNumerator q Z n φ s / initialDenominator q Z n (initialTwists φ A) s =
        (φ.map fun t => zetaBlock q (Z t.1) n t.2 s).prod

end Langlands.Endoscopy.CoTempered
