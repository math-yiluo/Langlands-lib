import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs

/-!
# Representation-theoretic inputs for composing archimedean presentations

Three statements about blocks of `GL_n(F)` and block inductions to `GL_N(F)`, `F = ℝ` or `ℂ`:
one growth exponent for all `K`-finite functions of an irreducible admissible block, the
independence of the image of the compact picture from the induction parameter, and the
admissibility of block inductions of admissible blocks. The last statement of the module says
that these, with the integrability of majorants, give the composition property
`UnnormalizedPresentationCompositionFor F` of presentations of unnormalized intertwining
operators. This module states the four propositions and proves none of them. See the paired
Markdown.
-/

noncomputable section

open scoped Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

/-- Uniform moderate growth over `F`: for every irreducible admissible block `b` of `GL_n(F)`
one exponent `r` bounds the growth of all `K`-finite functions `v` of `b`,
`|v(g)| ≤ C_v ‖g‖_H^r` with `‖g‖_H = max(1, ‖g‖, ‖g⁻¹‖)` the Library's `unitHeight` for the
operator norm. Only the constant `C_v` depends on `v`. -/
def BlockUniformModerateGrowthFor (F : Type) [RCLike F] : Prop :=
  ∀ (n : ℕ) (b : Block F n), b.IsIrreducibleAdmissible →
    ∃ r : ℕ, ∀ v ∈ b.KFinite, ∃ C : ℝ, ∀ g : Langlands.GeneralLinear n F,
      ‖v g‖ ≤ C * unitHeight (A := Matrix (Fin n) (Fin n) F) g ^ r

/-- Uniform moderate growth of the `K`-finite functions of irreducible admissible blocks over
`ℝ` and over `ℂ`. -/
def BlockUniformModerateGrowth : Prop :=
  BlockUniformModerateGrowthFor ℝ ∧ BlockUniformModerateGrowthFor ℂ

/-- Independence of the compact picture from the parameter over `F`: for every block shape `B`
and family of blocks `π`, the compact pictures of the `K`-finite functions of `I(π, s)` and of
`I(π, t)` form the same space of functions on `K × M`, for all `s, t ∈ ℂ^m`. -/
def CompactPictureParameterIndependenceFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s t : Fin B.length → ℂ),
    LinearMap.range (compactRestriction (π := π) (s := s)) =
      LinearMap.range (compactRestriction (π := π) (s := t))

/-- Independence of the compact picture from the parameter over `ℝ` and over `ℂ`. -/
def CompactPictureParameterIndependence : Prop :=
  CompactPictureParameterIndependenceFor ℝ ∧ CompactPictureParameterIndependenceFor ℂ

/-- Admissibility of block inductions over `F`: if every block `π_i` has an admissible
`(𝔤, K)`-module, then so does `I(π, s)` for every `s ∈ ℂ^m`. -/
def InducedAdmissibilityFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B), (∀ i, IsAdmissibleGKModule (π i).gkRep) →
    ∀ s : Fin B.length → ℂ, IsAdmissibleGKModule (inducedRep π s)

/-- Admissibility of block inductions of admissible blocks over `ℝ` and over `ℂ`. -/
def InducedAdmissibility : Prop :=
  InducedAdmissibilityFor ℝ ∧ InducedAdmissibilityFor ℂ

/-- Over `F` with its Borel σ-algebra, uniform moderate growth, independence of the compact
picture from the parameter, admissibility of block inductions and the integrability of
majorants together give the composition property of presentations of unnormalized
intertwining operators. -/
def UnnormalizedPresentationCompositionReductionFor (F : Type) [RCLike F] [MeasurableSpace F]
    [BorelSpace F] : Prop :=
  BlockUniformModerateGrowthFor F → CompactPictureParameterIndependenceFor F →
    InducedAdmissibilityFor F → IntertwiningMajorantIntegrabilityFor F →
      UnnormalizedPresentationCompositionFor F

/-- The reduction of the composition property of presentations to its inputs, over `ℝ` and
over `ℂ` with their Borel σ-algebras. -/
def UnnormalizedPresentationCompositionReduction : Prop :=
  UnnormalizedPresentationCompositionReductionFor ℝ ∧
    UnnormalizedPresentationCompositionReductionFor ℂ

end Langlands.NormalizedIntertwining.Archimedean
