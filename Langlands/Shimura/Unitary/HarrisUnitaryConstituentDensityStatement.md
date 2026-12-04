# Density of the compact-finite smooth constituent

`Langlands.Shimura.Unitary.HarrisUnitaryConstituentDensityStatement` states
`HarrisUnitaryConstituentDenseStatement n I d`. The file states the result and does not prove
it.

## Setting and notation

The notation is that of `HarrisUnitaryMatsushimaInputs`:

- `G¹ = HarrisUnitaryGroup n I d` is the norm-one group and `K = harrisUnitaryCompact n I d`
  its compact subgroup;
- `Δ` is a discrete subgroup of `G¹` whose left quotient `Δ \ G¹` is compact;
- `S∞ = harrisUnitarySmoothQuotient n I d Δ` is the space of smooth functions on the quotient,
  and `R∞ = harrisUnitarySmoothCompactAction n I d Δ` is right translation by `K` on it;
- `L : HarrisUnitaryQuotientL2 n I d Δ` is a square-integrable realization: a finite measure
  on the quotient, the unitary right regular representation `L.rightAction` on
  `Lp ℂ 2 L.measure`, and the injective equivariant embedding
  `L.smoothEmbedding : S∞ → Lp ℂ 2 L.measure` taking a smooth function to its class.

For a subspace `H` of `L²`, `harrisUnitaryConstituent L H` (from
`HarrisUnitarySmoothDifferential`) is the subspace of `S∞` of the functions `v` with
`L.smoothEmbedding v ∈ H` that are compact-finite, `FiniteVectors.IsFiniteVector R∞ v`: the
translates `R∞ k v` for `k ∈ K` span a finite-dimensional subspace of `S∞`.

## The statement

`HarrisUnitaryConstituentDenseStatement n I d` says: assume `1 < n`. For every discrete
subgroup `Δ` with compact quotient, every realization `L` and every closed subspace `H` of
`Lp ℂ 2 L.measure` with `L.rightAction g f ∈ H` for all `g ∈ G¹` and `f ∈ H`,

`H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure`.

Every element of `H` is thus a limit in `L²` of classes of compact-finite smooth functions
whose classes lie in `H`. The reverse inclusion holds by definition, because `H` is closed and
contains these classes; so the statement says that the closure of the image of the constituent
is exactly `H`. The hypothesis `1 < n` is the one shared by the statements of
`HarrisUnitaryMatsushimaInputs`; the statement does not involve a Lie action.

## Source

N. Wallach, *Real reductive groups I*, Pure and Applied Mathematics 132, Academic Press, 1988,
§3.3.5, printed p. 81. For a Hilbert representation `(π, H)` of a real reductive group with
`π|_K` unitary, Lemma 1.4.7 (printed p. 28) decomposes `H` as the Hilbert direct sum of its
`K`-isotypic components `H(γ)` and identifies `H(γ) = π(α_γ) H` for the normalized character
`α_γ` of `γ`; Wallach deduces from this identification that `H(γ) ∩ H^∞` is dense in `H(γ)`. He sets
`H_K` to be the algebraic direct sum of the spaces `H(γ) ∩ H^∞`, that is, the smooth vectors
`v` of `H` whose translates `π(K) v` span a finite-dimensional space, and concludes that `H_K`
is dense in `H`.

Here the representation is the restriction of `L.rightAction` to the closed invariant subspace
`H`. Its smooth vectors are classes of smooth functions on the quotient: A. Borel and
N. Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive
groups*, 2nd ed., Mathematical Surveys and Monographs 67, AMS, 2000, VII.3.1, printed p. 143.
Since `L.smoothEmbedding` is injective and commutes with right translation, a smooth function
is compact-finite exactly when its class is a `K`-finite vector. Under this identification
Wallach's `H_K` is the image of `harrisUnitaryConstituent L H` under `L.smoothEmbedding`, and
his density statement is the inclusion above.
