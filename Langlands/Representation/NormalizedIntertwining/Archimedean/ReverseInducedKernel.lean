import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphy

/-!
# Intertwining maps to the reversed block induction of discrete series of `GL_N(ℝ)` and `GL_N(ℂ)`

For discrete series blocks `δ_1, …, δ_r` in the sense of Mœglin–Waldspurger (1989), §I.3, and
`Re(s_1) ≥ ⋯ ≥ Re(s_r)`, every `(𝔤, K)`-map `I(δ, s) → I(wδ, ws)`, `w` the longest element of
`S_r`, vanishes on every proper `(𝔤, K)`-submodule of `I(δ, s)`: a consequence of Langlands'
classification. The module also states the reduction of MW §I.2 (1)
(`LanglandsQuotientImageStatement`) to this property and to MW §I.1 (2)
(`TemperedHolomorphyStatement`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For the archimedean data `S` of `F`: for irreducible admissible discrete series blocks `δ_i`
(MW §I.3) and `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, every `(𝔤, K)`-map `T : I(δ, s) → I(wδ, ws)`, with `w`
the order-reversing permutation, vanishes on every proper `(𝔤, K)`-submodule of `I(δ, s)`. -/
def ReverseInducedKernelFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock S (δ i) t) →
    ∀ s : Fin B.length → ℂ, Antitone (fun i => (s i).re) →
      ∀ (T : InducedMap δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s))
        (W : Submodule ℂ (inducedKFinite δ s)),
        IsGKSubmodule (inducedRep δ s) (inducedLie δ s) W → W ≠ ⊤ →
          W ≤ LinearMap.ker T.1

/-- The property `ReverseInducedKernelFor` for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def ReverseInducedKernelStatement : Prop :=
  ReverseInducedKernelFor ℝ realParameterSystem ∧ ReverseInducedKernelFor ℂ complexParameterSystem

/-- Reduction: MW §I.1 (2) for tempered blocks and the kernel property of maps to the reversed
induction imply MW §I.2 (1) for `GL_N(ℝ)` and `GL_N(ℂ)`. -/
def LanglandsQuotientImageReduction : Prop :=
  TemperedHolomorphyStatement → ReverseInducedKernelStatement → LanglandsQuotientImageStatement

end Langlands.NormalizedIntertwining.Archimedean
