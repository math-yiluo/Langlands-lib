import Langlands.Endoscopy.CoTempered.StarEquation
import Langlands.Endoscopy.CoTempered.NeighborSign

/-! # The three cases in the induction for (⋆)

The length coordinates in Lemma 7.2.3 of AGIKMS are `d = 2x + 1`, `t = 2y + 1`.
The test at `d - 2` includes the formal length zero only for `d = 2`.
-/

namespace Langlands.Endoscopy.CoTempered
open Parameter
open scoped Classical

universe u g r i o w v

/-- Data common to the co-tempered steps. The block `block` is the Weil class of
`ψ_GL`. The multiset records `φ₀`, the tempered parameter obtained by swapping the
two copies of `SL₂` in `ψ₀`. Its standard dimension measures descent. -/
structure StarCaseData (W : Type w) where
  D : StarData.{u,g,r,i,o}
  φ₀ : Multiset (W × ℕ)
  p₀ : W → ℕ → ℂ
  dim : W → ℕ
  block : W
  degree : (φ₀.map fun z => dim z.1 * z.2).sum = D.factors.n
  gl : D.factors.a.val = 1
  co : TemperedA (swapRep D.factors.ψ₀)

/-- Conditions (1)–(3) of Lemma 7.2.3 for the multiset of blocks `φ` and the
co-tempered generator values `p`. All length comparisons are within one parity. -/
structure StarChain {W : Type w} [DecidableEq W] (φ : Multiset (W × ℕ))
    (p : W → ℕ → ℂ) where
  ρ : W
  d : ℕ
  t : ℕ
  hd : 2 ≤ d
  dt : d ≤ t
  parity : t % 2 = d % 2
  mem : ∀ l, d ≤ l → l ≤ t → l % 2 = d % 2 → (ρ, l) ∈ φ
  single : ∀ l, d < l → l ≤ t → l % 2 = d % 2 → φ.count (ρ, l) = 1
  absent : ∀ l, t < l → l % 2 = d % 2 → (ρ, l) ∉ φ
  signs : ∀ l, d < l → l ≤ t → l % 2 = d % 2 → p ρ l = -p ρ (l - 2)

namespace StarChain
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (C : StarChain φ p)

/-- Multiplicity of the bottom block. -/
def m : ℕ := φ.count (C.ρ, C.d)

/-- The predecessor is present, including the formal `S₀` at `x = 1/2`. -/
def lower : Prop := C.d = 2 ∨ (C.ρ, C.d - 2) ∈ φ

/-- No predecessor, or equal signs. -/
def CaseA : Prop := ¬C.lower ∨ (C.lower ∧ p C.ρ C.d = formalValue p C.ρ (C.d - 2))

/-- Opposite signs and odd multiplicity greater than one. -/
def CaseB : Prop := C.lower ∧ p C.ρ C.d = -formalValue p C.ρ (C.d - 2) ∧ 1 < C.m ∧ Odd C.m

/-- Opposite signs and even multiplicity greater than one. -/
def CaseC : Prop := C.lower ∧ p C.ρ C.d = -formalValue p C.ρ (C.d - 2) ∧ 1 < C.m ∧ Even C.m

end StarChain

/-- The finite selection in Lemma 7.2.3. The input is one block detected by a
nonvanishing first derivative of the tempered dual. Only at multiplicity one does
that require nonvanishing of the full derivative in `S`. -/
def StarChainStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (S : DerivativeSystem.{w,v} W), S.Criterion →
    ∀ (σ : S.Rep) (p : W → ℕ → ℂ),
      (∀ ρ l, (ρ, l) ∈ S.param σ → p ρ l = correction (S.param σ) ρ l * S.gen σ ρ l) →
    ∀ (ρ : W) (l : ℕ), 2 ≤ l → (ρ, l) ∈ S.param σ →
      ((S.param σ).count (ρ, l) = 1 → S.deriv ρ l σ ≠ none) →
      ∃ C : StarChain (S.param σ) p, C.ρ = ρ ∧ l ≤ C.d ∧ C.d % 2 = l % 2 ∧
        (C.CaseA ∨ C.CaseB ∨ C.CaseC)

end Langlands.Endoscopy.CoTempered
