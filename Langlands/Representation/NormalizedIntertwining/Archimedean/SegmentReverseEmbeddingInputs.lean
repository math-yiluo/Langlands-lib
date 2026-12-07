import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductReduction

/-!
# Hermitian duality inputs for the reverse segment embedding

Mœglin–Waldspurger (1989), §I.9, proof of the Proposition, printed p. 638, for `F = ℝ` and
`F = ℂ`: step (4) applies Lemma I.8 to the triples `(δ̃_i, -b_i, -a_i)` and dualizes the
surjection obtained. This module states the Hermitian form of that dualization.

* `HasBlockHermitianPairing δ δ'`: a two-sided nondegenerate sesquilinear pairing of the
  `(𝔤, K)`-modules of two blocks of `GL_d(F)`, invariant under `K` and skew under the real Lie
  algebra `𝔤𝔩_d(F)`.
* `SegmentQuotientHermitianDualStatement`: for a discrete series `δ`, blocks realizing
  `J(δ, a, a + k)` and `J(δ, -a - k, -a)` admit such a pairing.
* `InducedHermitianTransposeStatement`: entrywise pairings of irreducible admissible blocks
  transpose a surjection between inductions at the parameters `-s̄` into an injection between
  the inductions at `s`, in the reverse direction.
* `DiscreteSeriesSegmentReverseEmbeddingReductionStatement`: the dual form of Lemma I.8
  (`DiscreteSeriesSegmentReverseEmbeddingStatement`) follows from Lemma I.8 for discrete series,
  the existence of segment quotients and the two duality statements.

See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The blocks `δ` and `δ'` of `GL_d(F)` admit an invariant Hermitian pairing: a map
`H : δ_K × δ'_K → ℂ` on their `K`-finite functions, conjugate-linear in the first variable and
linear in the second, with trivial left and right kernels, invariant under the diagonal action
of `K = O(d)` or `U(d)` (`H(k v, k w) = H(v, w)`), and satisfying
`H(X v, w) + H(v, X w) = 0` for every `X` in the real Lie algebra `𝔤𝔩_d(F)`. -/
def HasBlockHermitianPairing {F : Type} [RCLike F] {d : ℕ} (δ δ' : Block F d) : Prop :=
  ∃ H : δ.KFinite →ₗ⋆[ℂ] δ'.KFinite →ₗ[ℂ] ℂ,
    (∀ v, (∀ w, H v w = 0) → v = 0) ∧
    (∀ w, (∀ v, H v w = 0) → w = 0) ∧
    (∀ u v w, H (δ.gkRep u v) (δ'.gkRep u w) = H v w) ∧
    (∀ (X : Matrix (Fin d) (Fin d) F) v w,
      H (δ.gkLie (1 ⊗ₜ X) v) w + H v (δ'.gkLie (1 ⊗ₜ X) w) = 0)

/-- Hermitian duality of segment quotients, for the archimedean data `S` of `F`. Let `δ` be an
irreducible admissible discrete series block of `GL_d(F)` (MW §I.3), `k ∈ ℕ`, `a ∈ ℝ`, and
`J`, `J'` blocks of `GL_{(k + 1) d}(F)` realizing MW's `J(δ, a, a + k)` and
`J(δ, -a - k, -a)` (§I.5, p. 612; `IsSegmentQuotient`). Then `J` and `J'` admit an invariant
Hermitian pairing (`HasBlockHermitianPairing`). -/
def SegmentQuotientHermitianDualFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) (δ : Block F d),
    δ.IsIrreducibleAdmissible → (∃ t : ℝ, IsDiscreteSeriesBlock S δ t) →
    ∀ (k n : ℕ) (h : (k + 1) * d = n) (a : ℝ) (J J' : Block F n),
      IsSegmentQuotient J δ k hd h a →
      IsSegmentQuotient J' δ k hd h (-a - (k : ℝ)) →
      HasBlockHermitianPairing J J'

/-- Hermitian duality of segment quotients, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentQuotientHermitianDualStatement : Prop :=
  SegmentQuotientHermitianDualFor ℝ realParameterSystem ∧
    SegmentQuotientHermitianDualFor ℂ complexParameterSystem

/-- Hermitian transposition of maps between normalized parabolic inductions to `GL_N(F)`. Let
`B` and `C` be block shapes of `N`, `π, π'` families of irreducible admissible blocks for `B`
and `τ, τ'` for `C` such that `π_j` and `π'_j`, and `τ_j` and `τ'_j`, admit invariant Hermitian
pairings, and let `s ∈ ℂ^B`, `t ∈ ℂ^C`. If some map of `(𝔤, K)`-modules
`I(π', -s̄) → I(τ', -t̄)` is surjective, then some map of `(𝔤, K)`-modules
`I(τ, t) → I(π, s)` is injective. -/
def InducedHermitianTransposeFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B C : BlockShape N) (π π' : Blocks F B) (τ τ' : Blocks F C),
    (∀ j, (π j).IsIrreducibleAdmissible ∧ (π' j).IsIrreducibleAdmissible ∧
      HasBlockHermitianPairing (π j) (π' j)) →
    (∀ j, (τ j).IsIrreducibleAdmissible ∧ (τ' j).IsIrreducibleAdmissible ∧
      HasBlockHermitianPairing (τ j) (τ' j)) →
    ∀ (s : Fin B.length → ℂ) (t : Fin C.length → ℂ),
      (∃ p : InducedMap (B := B) π' (fun j => -star (s j))
          (B' := C) τ' (fun j => -star (t j)), Function.Surjective p.1) →
      ∃ ι : InducedMap (B := C) τ t (B' := B) π s, Function.Injective ι.1

/-- Hermitian transposition of maps between normalized parabolic inductions, for `GL_N(ℝ)` and
for `GL_N(ℂ)`. -/
def InducedHermitianTransposeStatement : Prop :=
  InducedHermitianTransposeFor ℝ ∧ InducedHermitianTransposeFor ℂ

/-- Reduction of the dual form of MW §I.8, Lemma (ii), for discrete series, used in step (4) of
the proof of Proposition I.9 (p. 638), for `GL_N(ℝ)` and `GL_N(ℂ)`: it follows from Lemma I.8
(ii) for discrete series, from the existence of blocks realizing `J(δ, a, a + k)`, from the
Hermitian duality of segment quotients and from the Hermitian transposition of maps between
inductions. -/
def DiscreteSeriesSegmentReverseEmbeddingReductionStatement : Prop :=
  DiscreteSeriesSegmentDiagramStatement →
  SegmentQuotientExistenceStatement →
  SegmentQuotientHermitianDualStatement →
  InducedHermitianTransposeStatement →
  DiscreteSeriesSegmentReverseEmbeddingStatement

end Langlands.NormalizedIntertwining.Archimedean
