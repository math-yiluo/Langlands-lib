import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair

/-! # The `K`-finite vectors of an irreducible unitary representation of `∏_i U(p_i, q_i)`

Let `σ = harrisArchimedeanInvolution n I d` be the product over a finite index set `I` of the
involutions `X ↦ J_i X^* J_i` of `Matrix (Fin n) (Fin n) ℂ`, with `J_i = signatureMatrix n p_i`,
`p_d = n - 1` and `p_i = n` for `i ≠ d`; let `σ.unitary` be its unitary group and
`K₀,∞ = harrisUnitaryK n I d` the subgroup of the `g` whose component at `d` commutes with
`J_d`. For `n ≥ 1`, `σ.unitary = U(n - 1, 1) × ∏_{i ≠ d} U(n)` with maximal compact subgroup
`K₀,∞`; for `n = 0` both groups are trivial. The proposition
`HarrisUnitaryKFiniteIrreducibilityStatement`
asserts that in a strongly continuous irreducible unitary representation of `σ.unitary` on a
Hilbert space, a nonzero `K₀,∞`-stable space of `K₀,∞`-finite vectors that is closed under the
derivatives along the tangent curves of `σ.unitary` contains every `K₀,∞`-finite vector.

This is Harish-Chandra's theorem that the `K`-finite vectors of an irreducible unitary
representation of a linear connected reductive group form an irreducible `(𝔤, K)`-module, in
the form of Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*
(1986), Theorem 8.1, Proposition 8.5, Theorem 8.9 and Corollary 8.10. The file states the result
and does not prove it. See `HarrisUnitaryKFiniteIrreducibilityStatement.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

/-- **Irreducibility of the `K₀,∞`-finite vectors of an irreducible unitary representation of
`σ.unitary`**, which is `∏_i U(p_i, q_i)` for `n ≥ 1` and trivial for `n = 0` (Harish-Chandra;
Knapp 1986, Theorem 8.1, Proposition 8.5, Theorem 8.9, Corollary 8.10).

Data: `n : ℕ`; a finite index set `I` with decidable equality and `d : I`; a complex Hilbert
space `H`; a homomorphism `π : σ.unitary →* (H →L[ℂ] H)`, `σ = harrisArchimedeanInvolution n I d`.
Hypotheses: every `π g` preserves inner products; every orbit `g ↦ π g x` is continuous for the
topology of `σ.unitary` as a subgroup of `(I → Matrix (Fin n) (Fin n) ℂ)ˣ`; the only closed
subspaces of `H` invariant under every `π g` are `⊥` and `⊤`. For a subspace `W ≠ ⊥` of `H`
such that every `w ∈ W` is `K₀,∞`-finite (the span of `π(k) w`, `k ∈ K₀,∞ = harrisUnitaryK n I d`,
is finite-dimensional), `W` is invariant under every `π k`, `k ∈ K₀,∞`, and for every curve `c`
in `σ.unitary` through `1` with tangent vector `X` (`IsHarrisUnitaryTangent c X`) and every
`w ∈ W` the curve `t ↦ π (c t) w` has at `t = 0` a derivative lying in `W`.

Conclusion: every `K₀,∞`-finite vector of `H` lies in `W`. -/
def HarrisUnitaryKFiniteIrreducibilityStatement : Prop :=
  ∀ (n : ℕ) (I : Type) [Finite I] [DecidableEq I] (d : I)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : (harrisArchimedeanInvolution n I d).unitary →* (H →L[ℂ] H)),
    (∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) →
    (∀ x, Continuous fun g => π g x) →
    (∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ g, ∀ x ∈ Q, π g x ∈ Q) → Q = ⊥ ∨ Q = ⊤) →
    ∀ W : Submodule ℂ H, W ≠ ⊥ →
      (∀ w ∈ W, Module.Finite ℂ
        (Submodule.span ℂ (Set.range fun k : harrisUnitaryK n I d => π k w))) →
      (∀ k : harrisUnitaryK n I d, ∀ w ∈ W, π k w ∈ W) →
      (∀ (c : ℝ → (harrisArchimedeanInvolution n I d).unitary)
        (X : HarrisUnitaryLieAlgebra n I), IsHarrisUnitaryTangent c X →
        ∀ w ∈ W, ∃ w' ∈ W, HasDerivAt (fun t => π (c t) w) w' 0) →
      ∀ x : H, Module.Finite ℂ
        (Submodule.span ℂ (Set.range fun k : harrisUnitaryK n I d => π k x)) → x ∈ W

end Langlands.Shimura
