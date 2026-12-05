# The `K`-finite vectors of an irreducible unitary representation of `∏_i U(p_i, q_i)`

Module `Langlands.Shimura.Unitary.HarrisUnitaryKFiniteIrreducibilityStatement`, namespace
`Langlands.Shimura`.

## Setting

For `n : ℕ`, a finite index set `I` with decidable equality and `d : I`,
`σ = harrisArchimedeanInvolution n I d` is the involution of `I → Matrix (Fin n) (Fin n) ℂ`
acting at each index `i` by `X ↦ J_i X^* J_i`, where `J_i` is the diagonal signature matrix
`signatureMatrix n p_i` with `p_d = n - 1` and `p_i = n` for `i ≠ d`. Its unitary group
`σ.unitary` is the subgroup of `(I → Matrix (Fin n) (Fin n) ℂ)ˣ` of the `g` with `g σ(g) = 1`,
with the topology of a subgroup of the units of `I → Matrix (Fin n) (Fin n) ℂ`. The subgroup
`K₀,∞ = harrisUnitaryK n I d` consists of the `g ∈ σ.unitary` whose component at `d` commutes
with `J_d`.

For `n ≥ 1`, `J_d` has signature `(n - 1, 1)` and `J_i` signature `(n, 0)` for `i ≠ d`, so
`σ.unitary` is `U(n - 1, 1) × ∏_{i ≠ d} U(n)`, and `K₀,∞` is its maximal compact subgroup
`U(n - 1) × U(1) × ∏_{i ≠ d} U(n)`, the fixed points of `g ↦ (g^*)⁻¹`. For `n = 0` the matrix
algebra at each index is zero, so `σ.unitary` and `K₀,∞` are the trivial group. A curve `c` in
`σ.unitary` has tangent vector `X ∈ HarrisUnitaryLieAlgebra n I = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` at `0`
(`IsHarrisUnitaryTangent c X`) when `c(0) = 1` and every matrix entry of `c(t)` has derivative
the corresponding entry of `X` at `t = 0`. These objects are defined in the Library modules
`Langlands.Shimura.Unitary.Domain`, `Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient`
and `Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair`.

## Statement

`HarrisUnitaryKFiniteIrreducibilityStatement` is the following proposition.

Let `n`, `I` (in `Type`, finite, with decidable equality) and `d : I` be as above, let `H` be a
complex Hilbert space (in `Type`) and let `π : σ.unitary →* (H →L[ℂ] H)` be a homomorphism such
that

* every `π g` preserves inner products: `⟪π g x, π g y⟫ = ⟪x, y⟫`;
* every orbit map `g ↦ π g x` is continuous on `σ.unitary`;
* the only closed subspaces `Q` of `H` with `π g Q ⊆ Q` for all `g` are `⊥` and `⊤`.

Let `W` be a subspace of `H` with `W ≠ ⊥` such that

* every `w ∈ W` is `K₀,∞`-finite: the span of `{π k w | k ∈ K₀,∞}` is finite-dimensional;
* `π k w ∈ W` for all `k ∈ K₀,∞` and `w ∈ W`;
* for every curve `c : ℝ → σ.unitary` and `X` with `IsHarrisUnitaryTangent c X` and every
  `w ∈ W`, there is `w' ∈ W` such that `t ↦ π (c t) w` has derivative `w'` at `t = 0`.

Then every `K₀,∞`-finite vector `x ∈ H` (the span of `{π k x | k ∈ K₀,∞}` is
finite-dimensional) lies in `W`.

The derivative in the last hypothesis is a derivative of a curve in `H`, so `w'` is determined
by `c` and `w`. No hypothesis is put on `n`; the case `n = 0`, where the group is trivial, is
treated at the end of the explanation of how the statement follows from the source.

## Source

A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
Princeton University Press, 1986, Chapter VIII (scanned; PDF page = printed page + 14):

* Theorem 8.1 (printed p. 205): for a linear connected reductive group `G` and an irreducible
  unitary representation `π`, each `K` type occurs with multiplicity at most its dimension; so
  `π` is admissible (printed p. 207).
* Proposition 8.5 (printed p. 208): for an admissible representation, every `K`-finite vector
  is a `C^∞` vector and the space of `K`-finite vectors is stable under `π(𝔤)`.
* Theorem 8.9 (printed p. 212): for an admissible representation, the closure of any
  `𝔤`-invariant subspace of `K`-finite vectors is `G`-invariant.
* Corollary 8.10 (printed p. 212): the closed `G`-invariant subspaces `U` correspond to the
  `𝔤`-invariant subspaces `U₀` of `K`-finite vectors, by `U₀ = U ∩ V₀` and `U = Ū₀`.

## How the statement follows from the source

Let `n ≥ 1`. The group `σ.unitary` is a closed group of complex matrices (block diagonal over the finite
set `I`) stable under conjugate transpose, and connected, since each `U(p, q)` is; so it is a
linear connected reductive group in Knapp's sense, with maximal compact subgroup `K₀,∞`. A
representation in Knapp's sense is strongly continuous, which is the continuity hypothesis.

By Theorem 8.1, `π` is admissible, and by Proposition 8.5 every vector of `W` is smooth. For
`X` in the real Lie algebra `{X | X + σ(X) = 0}` of `σ.unitary`, the curve `c(t) = exp(tX)` is
a tangent curve with tangent vector `X`, and the derivative of `t ↦ π(exp(tX)) w` at `0` is
`π(X) w`; the last hypothesis therefore says that `π(X) W ⊆ W` for `X` in the real Lie algebra,
and hence, `W` being a complex subspace, for `X ∈ 𝔤`. By Theorem 8.9 the closure of `W` is
`G`-invariant, and it is not `⊥`, so it is `H` by irreducibility.

It remains to see that `W = W̄ ∩ V₀`, where `V₀` is the space of `K₀,∞`-finite vectors; this is
the identity `U₀ = Ū₀ ∩ V₀` behind Corollary 8.10, and it uses that `W` is `K₀,∞`-stable. For a
`K₀,∞` type `τ`, let `E_τ` be the orthogonal projection on the `τ`-isotypic subspace `H_τ`,
which is finite-dimensional by admissibility. Since `W` is `K₀,∞`-stable and consists of
`K₀,∞`-finite vectors, `E_τ W ⊆ W ∩ H_τ`. A `K₀,∞`-finite vector `x` is the finite sum of its
components `E_τ x`, and `E_τ x ∈ E_τ(W̄) ⊆ closure(W ∩ H_τ) = W ∩ H_τ`, the last subspace being
finite-dimensional. Hence `x ∈ W`.

For `n = 0` the groups `σ.unitary` and `K₀,∞` are trivial, so every vector of `H` is
`K₀,∞`-finite, and the source is not needed. Choose `w ∈ W` with `w ≠ 0`. Its complex span is a
nonzero closed subspace of `H`, invariant under `π(1) = 1`, so by irreducibility it is `H`.
Since it is contained in `W`, `W = H`, and every vector of `H` lies in `W`.

The module states the proposition and does not prove it.
