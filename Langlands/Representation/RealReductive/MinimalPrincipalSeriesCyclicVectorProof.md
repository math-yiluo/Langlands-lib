# A cyclic vector of a minimal principal series deep in the positive chamber

This module proves `Langlands.RealReductive.MinimalPrincipalSeriesCyclicVectorStatement`
(module `MinimalPrincipalSeriesCyclicVectorStatement`) as the theorem
`Langlands.RealReductive.minimalPrincipalSeriesCyclicVector`: for a linear real reductive group
of inner type, a minimal parabolic pair `P` and minimal principal series data `d` (an
irreducible unitary finite-dimensional `σ` of `M` and an exponent `ν`) with
`ν - ρ ∈ P.positiveConeTranslate 0`, some smooth `K`-finite vector `x` of the induced
representation has a dense `G`-span.

Notation: `K` the maximal compact subgroup, `π_ν = ParabolicPair.normalizedInductionRep σ ν`
on the Hilbert space `V` of covariant functions in `L²(K, E)`, `x_χ` the vector of a continuous
covariant function `χ` on `K` (`ParabolicPair.compactPictureVector`), `λ = -ν̄`, and
`Λ_w = ParabolicPair.oppositeLimit σ λ w` the opposite-cell limit function of `w ∈ E`.

## Results

- `Langlands.RealReductive.mem_orthogonal_span_range_iff`: in an inner product space, `z` is
  orthogonal to the span of a family exactly when it is orthogonal to each member.
- `ParabolicPair.normalizedInductionRep_mul_apply`,
  `ParabolicPair.normalizedInductionRep_mul_inv_apply`: `π_ν(g h) = π_ν(g) π_ν(h)` and
  `π_ν(g) π_ν(g⁻¹) = 1` on vectors.
- `ParabolicPair.inner_normalizedInductionRep_compact`: `K` acts unitarily.
- `ParabolicPair.compact_mem_orthogonal`,
  `ParabolicPair.starProjection_normalizedInductionRep_compact`: the orthogonal complement of a
  `K`-invariant subspace is `K`-invariant, and the orthogonal projection onto a `K`-invariant
  closed subspace commutes with `K`.
- `ParabolicPair.exists_continuous_mem_of_ne_bot`: a nonzero closed `K`-invariant subspace `W`
  contains `x_χ` for a continuous covariant `χ` with `χ(1) ≠ 0`.
- `ParabolicPair.exists_continuous_mem_apply_one_eq` (minimal pair, irreducible
  finite-dimensional `σ`): for such `W`, every `w ∈ E` is `χ(1)` for some continuous covariant
  `χ` with `x_χ ∈ W`.
- `ParabolicPair.exists_mem_harishChandraSpace_inner_ne_zero`: for `Λ ≠ 0` some smooth
  `K`-finite `x` has `⟪x, Λ⟫ ≠ 0`.
- `ParabolicPair.exists_compactPictureVector_eq_of_mem`: a smooth `K`-finite vector is `x_ψ` for
  a continuous covariant `ψ`.
- `ParabolicPair.topologicalClosure_span_eq_top_of_inner_ne_zero` (inner type, minimal pair,
  unitary irreducible finite-dimensional `σ`, `Re ν - ρ` with trace dual `H_μ` in the open
  chamber): if `Λ` is represented almost everywhere by `Λ_{w₀}` and `⟪x_ψ, Λ⟫ ≠ 0`, then the
  closed span of `π_ν(G) x_ψ` is `V`.
- `ParabolicPair.exists_cyclicVector_of_positive`: the statement for the Hilbert representation
  `P.normalizedInduction σ ν`, with the hypotheses on `σ` and `ν` given separately.
- `Langlands.RealReductive.minimalPrincipalSeriesCyclicVector`: the statement.

## Proofs

Projection lemma: the projection `Q` onto `W` commutes with `K`, so it maps `K`-finite
vectors to `K`-finite vectors; as the smooth `K`-finite vectors are dense
(`dense_harishChandraSpace`) and `Q ≠ 0`, some smooth `K`-finite `y` has `Q y ≠ 0`. Then `Q y`
is `K`-finite, hence `Q y = x_ψ` for a continuous covariant `ψ`
(`ParabolicPair.exists_continuousMap_toLp_of_compactFinite`); `ψ(k₀) ≠ 0` for some `k₀`, and
the left translate of `ψ` by `k₀⁻¹` (`ParabolicPair.compactTranslate`) has a nonzero value at
`1` and its vector `π_ν(k₀⁻¹) Q y` lies in `W`.

Values at `1`: the values `χ(1)` for continuous covariant `χ` with `x_χ ∈ W` form a subspace
`T` of `E`. It is `M`-invariant: for `m ∈ M ⊆ K` (minimal pair,
`ParabolicPair.mem_maximalCompact_of_mem_zeroLeviSubgroup`), the translate of `χ` by `m`
has vector `π_ν(m) x_χ ∈ W` and value `χ(m⁻¹) = σ(m) χ(1)` at `1`. It is nonzero by the
projection lemma, so `T = E` by irreducibility.

Cyclicity: let `S` be the span of `π_ν(G) x`, `x = x_ψ`. If `S^⊥ ≠ 0`, then `S^⊥` is closed and
`K`-invariant (`π_ν(k)` is unitary and `π_ν(g) x = π_ν(k) π_ν(k⁻¹ g) x`), so `S^⊥` contains
`x_χ` with `χ(1) = w₀`. Then all pairings `⟪π_ν(b_m) x, x_χ⟫` vanish, and by the pairing
formula (`ParabolicPair.inner_normalizedInductionRep_splitPartExp`) so do the integrals
`∫_K ⟪ψ(k), X^χ(b_m k b_m⁻¹)⟫ dk`. Their limit
(`ParabolicPair.tendsto_integral_inner_compactExtension_splitFlow`) is
`∫_K ⟪ψ(k), Λ_{w₀}(k)⟫ dk = ⟪x, Λ⟫ ≠ 0`, a contradiction. Hence `S^⊥ = 0` and the closure of
`S` is `S^⊥⊥ = V` (`Submodule.orthogonal_orthogonal_eq_closure`).

Assembly: the trace dual `H_μ` of `μ = Re ν - ρ` lies in the open chamber
(`ParabolicPair.positiveLanglandsParameterTraceDual`). If `V = 0`, then `x = 0` works.
Otherwise the projection lemma for `W = V` gives `χ₀` with `w₀ = χ₀(1) ≠ 0`; its limit vector
`Λ` (`ParabolicPair.exists_vector_ae_eq_oppositeLimit`) is nonzero
(`ParabolicPair.ne_zero_of_ae_eq_oppositeLimit`); density gives a smooth `K`-finite `x` with
`⟪x, Λ⟫ ≠ 0`, and `x` is cyclic. The data `d` supply `σ`, `ν` and the hypotheses on `σ`, and
`d.frechetRepresentation` is `P.normalizedInduction σ ν` viewed as a Fréchet representation.

`set_option maxHeartbeats 800000 in` is set for
`ParabolicPair.topologicalClosure_span_eq_top_of_inner_ne_zero` and
`ParabolicPair.exists_cyclicVector_of_positive`: each rewrite and case split in them
type-checks motives over the induced Hilbert space, and their elaboration as a whole needs more
than the default 200000 heartbeats.

## Source

Wallach, *Real Reductive Groups I* (1988), 5.3.1–5.3.4 (printed pp. 144–148) and the proof of
Theorem 5.4.1 (1) in 5.4.2 (printed pp. 149–150). In 5.4.2, if a `K`-finite `f` with nonzero
intertwining integral `J(f)` (5.3.3) does not generate, a nonzero `K`-finite `g` orthogonal to
the closure of its span can be translated so that `g(1) ≠ 0`. The leading coefficient of
`⟨π(a_t m) f, g⟩` along the positive chamber (Theorem 5.3.4) is `⟨σ(m) J(f), g(1)⟩`, which
must vanish for all `m`, and the irreducibility of `σ` forces `g(1) = 0`. This module follows
the same scheme in the compact picture, with the roles of the two vectors exchanged. The
leading coefficient is the pairing `⟨x, Λ_{w₀}⟩` with the opposite-cell limit vector, obtained
by dominated convergence (modules `CyclicVectorFlowLimit` and `CyclicVectorPairingLimit`).
Irreducibility of `σ` supplies a vector of `S^⊥` with the prescribed value `w₀` at `1`, and the
cyclic vector `x` comes from the density of the smooth `K`-finite vectors.
