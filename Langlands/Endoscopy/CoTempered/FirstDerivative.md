# The first derivative witness of AGIKMS Lemma 7.2.3

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3: the first sentences of the proof of Lemma 7.2.3 (p. 125),
Definition C.2.1 (derivatives), Lemma C.2.3 (Aubert duality and derivatives) and
Theorem C.4.3 (highest derivatives of tempered representations).

## Mathematics

Let `ψ₀ = φ̂₀` be a co-tempered A-parameter of good parity for a classical group
`G₀`, let `π₀ ∈ Π_{ψ₀}`, and let `σ = π̂₀` be its Aubert dual, a tempered
representation in `Π_{φ₀}`. Suppose `π₀` is not almost supercuspidal
(Definition 7.2.1). Then some Jacquet module of `π₀` along a maximal parabolic
with Levi `GL_k(E) × G'` has an irreducible constituent `ρ ⊗ τ` with `ρ`
supercuspidal and not unitarizable. The claim proved here is:

> there is a block `ρ₁ ⊠ S_l` of `φ₀` with `l ≥ 2` such that, if it has
> multiplicity one in `φ₀`, the derivative `D_{ρ₁|·|^x}(σ)`, `l = 2x + 1`, is
> nonzero.

The argument:

1. Write `ρ = ρ₀ ⊗ |det|^s` with `ρ₀` unitarizable supercuspidal and `s` real.
   Since `ρ` is not unitarizable, `s ≠ 0`.
2. By Lemma C.2.3, `(D_ρ(π₀))^ = D_{ᶜρ^∨}(π̂₀)`, and `π̂₀ = σ` because Aubert
   duality is an involution. Since `D_ρ(π₀) ≠ 0`, the representation
   `ᶜρ^∨ = ᶜρ₀^∨ ⊗ |det|^{-s}`, a unitarizable supercuspidal twisted by
   `|det|^{-s}`, occurs in a Jacquet module of `σ`.
3. Casselman's criterion for the tempered `σ` gives `-s ≥ 0`, so `x := -s > 0`.
4. Good parity: the supercuspidal support of `σ` consists of representations
   `ρ_b|·|^z` with `b` a Weil class occurring in `φ₀` and `2z ∈ ℤ`. Hence
   `ᶜρ₀^∨ = ρ_b` for a block class `b` of `φ₀`, which is conjugate-self-dual
   because `φ₀` has good parity, and `x` is a half-integer. Then
   `l := 2x + 1` is an integer with `l ≥ 2`.
5. The first claim of Theorem C.4.3: if `φ₀` does not contain `ρ_b ⊠ S_{2x+1}`
   then `D_{ρ_b|·|^x}(σ) = 0`. As `ρ_b|·|^x` occurs, `ρ_b ⊠ S_l ⊂ φ₀`.
6. If the multiplicity of `ρ_b ⊠ S_l` is one, the highest derivative at full
   multiplicity is the first derivative `D_{ρ_b|·|^x}(σ)`, which is nonzero by
   step 2.

The paper states step 4 as "since `φ₀` is of good parity, `ρ₁` must be
conjugate-self-dual and `x` must be a half-integer" and phrases step 2 directly
with the negative exponent `ρ₁|·|^{-x}` in the Jacquet module of `π₀`; the
argument above reaches the same block through the tempered dual, which is where
the derivatives of the `DerivativeSystem` live.

## Lean

* `FirstDerivativeWitness S σ` is the proposition
  `∃ ρ l, 2 ≤ l ∧ (ρ, l) ∈ S.param σ ∧ ((S.param σ).count (ρ, l) = 1 → S.deriv ρ l σ ≠ none)`,
  the hypothesis on the block in `StarChainStatement`.
* `IsDetTwist T ρ ρ₀ s` says `ρ ≅ ρ₀ ⊗ |det|_E^s`: a linear isomorphism
  `e` of the carriers with `ρ g (e v) = |det g|^s • e (ρ₀ g v)`, where
  `|det g|` is `T.determinantNorm k g` for the normalized absolute value of the
  local field data `T : LocalFieldData E`.
* `ClassicalLevi.OccursTwist L T π A s` says that for some irreducible
  supercuspidal unitarizable `ρ₀` of `GL_k(E)` satisfying `A`, some
  `ρ ≅ ρ₀ ⊗ |det|^s` and some `τ`, the external tensor `ρ ⊗ τ` occurs in the
  normalized Jacquet module of `π` along `L` (`ClassicalLevi.Occurs`).
  `ClassicalParabolics.OccursTwist C T π A s` asks this along some maximal proper
  parabolic of `C`.
* `FirstWitnessRealization X E C S σ` realizes `σ : S.Rep` by an actual smooth
  representation `rep` of `X.D.G₀` and records the inputs of the argument:
  - `param`: the parameter of `σ` in `S` is `X.φ₀`;
  - `attached b k ρ₀`: `ρ₀` is the unitary supercuspidal representation of
    `GL_k(E)` attached to the Weil class `b`;
  - `twist`: step 1, for every irreducible supercuspidal of every `GL_k(E)`,
    `k > 0`;
  - `aubert`: step 2, an exponent `s` occurring in `π₀ = X.D.π₀` gives the
    exponent `-s` in `rep`;
  - `casselman`: step 3, exponents occurring in `rep` are nonnegative;
  - `goodParity`: step 4, an exponent `s` occurring in `rep` occurs with a
    representation attached to a class `b` that appears in `X.φ₀`, and `2s` is
    an integer;
  - `support`: step 5, if a representation attached to `b` occurs in `rep` at
    exponent `(d - 1)/2` with `d ≥ 2`, then `(b, d) ∈ X.φ₀`;
  - `deriv`: step 6, for a block `(b, d)` of `S.param σ` with `d ≥ 2` and
    multiplicity one, `S.deriv b d σ ≠ none` exactly when a representation
    attached to `b` occurs in `rep` at exponent `(d - 1)/2`.
* `IsDetTwist.isUnitarizable_zero`: a twist by `|det|^0` of a unitarizable
  representation is unitarizable.
* `firstDerivativeWitness R h` proves `FirstDerivativeWitness S σ` from a
  realization `R` and `h : ¬ IsAlmostSupercuspidal C X.D.π₀`.

### The proof

Irreducibility of `X.D.π₀` holds because it is the chosen model of an
irreducible isomorphism class (`IrreducibleIsoClass.exists_eq`), so the negation
of `IsAlmostSupercuspidal` yields a maximal parabolic `P` and an irreducible
supercuspidal, non-unitarizable `ρ` occurring with some `τ`. The field `twist`
writes `ρ` as `ρ₀ ⊗ |det|^s`; `s ≠ 0` by `IsDetTwist.isUnitarizable_zero`.
Then `aubert`, `casselman` give an occurrence at `-s > 0` in `rep`, `goodParity`
gives `b` and an integer `m = -2s ≥ 1`, and `d = m + 1 ≥ 2` satisfies
`(d - 1)/2 = -s`. The field `support` gives `(b, d) ∈ X.φ₀ = S.param σ`, and at
multiplicity one `deriv` turns the occurrence into `S.deriv b d σ ≠ none`.

### Scope

The fields of `FirstWitnessRealization` are hypotheses on the realization; this
file proves none of the results of steps 1–6 for any group. The relation
`attached` is supplied with the realization: the file does not construct the
local Langlands correspondence for `GL_k(E)`. Conjugate-self-duality of the
class `b` is not used by the Lean proof, which only needs `(b, d) ∈ X.φ₀`.
