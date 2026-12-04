# Completeness of the smooth functions on a compact quotient of the norm-one group

Module `Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessStatement`. It states one
proposition, `HarrisUnitarySmoothCompletenessStatement n I d`, and does not prove it.

## Setting

The objects are those of `HarrisUnitaryMatsushimaInputs`:

- `G¹ = HarrisUnitaryGroup n I d`, the norm-one group, and `Δ` a discrete subgroup
  (`DiscreteTopology Δ`) with compact quotient `LeftQuotient Δ = Δ \ G¹`;
- `S∞ = harrisUnitarySmoothQuotient n I d Δ`, the smooth complex functions on `Δ \ G¹`
  (smooth after pullback to `G¹` in right translates of the exponential chart);
- `π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞` a Lie algebra action on `S∞` satisfying
  `IsHarrisUnitarySmoothQuotientDifferential`: for a tangent curve `γ` of `X`,
  `(π X f)(q)` is the derivative at `0` of `t ↦ f(q · γ(t))`;
- `L : HarrisUnitaryQuotientL2 n I d Δ`, a square-integrable realization: a finite Borel
  measure `L.measure` on `Δ \ G¹` on which right translation acts unitarily
  (`L.rightAction`), with an injective equivariant linear map
  `ι = L.smoothEmbedding : S∞ → L²(Δ \ G¹)` sending a smooth function to its class.

For a word `w = [X₁, …, X_m]` in `𝔤¹`, `(w.map π).prod` is the operator
`π(X₁) ⋯ π(X_m)` (the empty word gives the identity).

## Statement

For `1 < n`, every `Δ`, `π`, `L` as above and every sequence `f : ℕ → S∞`: if, for every word
`w`, the sequence `k ↦ ι(π(X₁) ⋯ π(X_m) f k)` is a Cauchy sequence in `L²`, then there is a
smooth function `g ∈ S∞` such that, for every word `w`,

`ι(π(X₁) ⋯ π(X_m) f k) → ι(π(X₁) ⋯ π(X_m) g)` in `L²` as `k → ∞`.

In other words, `S∞` is sequentially complete for the family of seminorms
`f ↦ ‖ι(π(X₁) ⋯ π(X_m) f)‖`, which is the topology of the smooth vectors of the right regular
representation on `L²(Δ \ G¹)`.

## Source

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, 2nd ed., AMS 2000:

- Theorem III.7.5 (printed p. 72): for a compact homogeneous space `M = G/H` and a Hermitian
  `G`-vector bundle `E`, the space of `C^∞` vectors of the `L²` sections is the space of
  `C^∞` sections, and the topology of the `C^∞` vectors, given by the seminorms
  `‖π(u) f‖` (`u` in the enveloping algebra), is the `C^∞` topology. Its proof uses
  Sobolev's lemma.
- Corollary III.7.9 (printed p. 73): the same for `L²(Γ\G)`-type induced representations
  with `Γ` discrete and cocompact.
- VII.3.1 (printed p. 143): with `E = ℂ`, "it follows from (III, 7.9) that
  `(I₂(E))^∞ = I^∞(E)`, topologically", i.e. the smooth functions on `Γ \ G` are the smooth
  vectors of `L²(Γ \ G)` with their Fréchet topology.

The statement is the completeness half of this identification, expressed with the
seminorms of the smooth vectors: the space of smooth vectors of a unitary representation,
with the seminorms `‖π(u) f‖`, is a Fréchet space, and III.7.9 identifies it with `S∞`
through `ι`, with `π(X)` acting as the derivative of right translation. A sequence that is
Cauchy for all these seminorms therefore converges, in all of them, to the class of a smooth
function. The words in `𝔤¹` span the image of the enveloping algebra, since the Lie action is
linear.

The measure of `L` need not be normalized: it is invariant under right translation (the
action `L.rightAction` is unitary and is given by right translation) and nonzero (`ι` is
injective), so it is a positive multiple of the invariant measure of `Δ \ G¹`, the measure for
which Borel–Wallach state the result. Rescaling the measure rescales all seminorms by the
same factor and does not change Cauchy sequences or limits.

## Use

`HarrisUnitarySmoothSeparationReduction` proves
`HarrisUnitarySmoothSeparationStatement n I d` from this statement
(`harrisUnitarySmoothSeparation_of_completeness`): it makes `S∞` into a Fréchet space in
these seminorms, as in the proof of Borel–Wallach, Lemma VII.3.3.
