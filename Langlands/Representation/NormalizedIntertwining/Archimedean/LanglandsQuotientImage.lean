import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# The Langlands quotient as the image of the longest archimedean normalized operator

Mœglin–Waldspurger (1989), §I.2 (1), p. 609, for `F = ℝ` and `F = ℂ`: for discrete series
`δ_1, …, δ_r` in the sense of MW §I.3 and `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, with `w` the longest
element of `S_r`, `N(w, δ, ·)` is holomorphic at `s`, and its image is the unique irreducible
quotient of `I(δ, s)`, the Langlands quotient. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MW §I.2 (1) for the archimedean data `S` of `F`: for irreducible admissible discrete series
blocks `δ_i` (MW §I.3) and `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, `N(w, δ, ·)` for `ψ_a` is holomorphic at
`s` for the order-reversing permutation `w`, and the kernel of its value is the unique maximal
proper `(𝔤, K)`-submodule of `I(δ, s)`: a proper `(𝔤, K)`-submodule containing every proper
`(𝔤, K)`-submodule. Equivalently, the image is irreducible and is the only irreducible
quotient of `I(δ, s)`. -/
def LanglandsQuotientImageFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock S (δ i) t) →
    ∀ s : Fin B.length → ℂ, Antitone (fun i => (s i).re) →
      IsNormalizedHolomorphicAt S a Fin.revPerm δ s ∧
        ∀ A, IsNormalizedValue S a Fin.revPerm δ s A →
          IsGKSubmodule (inducedRep δ s) (inducedLie δ s) (LinearMap.ker A.1) ∧
            LinearMap.ker A.1 ≠ ⊤ ∧
            ∀ W : Submodule ℂ (inducedKFinite δ s),
              IsGKSubmodule (inducedRep δ s) (inducedLie δ s) W → W ≠ ⊤ →
                W ≤ LinearMap.ker A.1

/-- MW §I.2 (1) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def LanglandsQuotientImageStatement : Prop :=
  LanglandsQuotientImageFor ℝ realParameterSystem ∧
    LanglandsQuotientImageFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
