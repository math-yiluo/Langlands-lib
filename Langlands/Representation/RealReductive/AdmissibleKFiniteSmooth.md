# `K`-finite vectors of admissible Fréchet representations

Module: `Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth`.

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact
subgroup `K = R.maximalCompact`, and `π` a Fréchet representation of `G` on `V = π.Space`.
This module proves part (i) of `AdmissibleFiniteVectorsSmoothStatement` (every `K`-finite
vector of an admissible `π` is smooth; Knapp, *Representation Theory of Semisimple Groups*
(1986), Proposition 8.5, printed p. 208) and three of the four facts that make up part (iii).
Two of them are in Knapp 1986, printed p. 212, the paragraph preceding Theorem 8.9 and the
proof of Corollary 8.10: the `K`-finite vectors of a closed `G`-invariant subspace form a
`𝔤`-invariant subspace dense in it. The third is the equality `Ū₀ ∩ V₀ = U₀` in the statement
of Corollary 8.10. The fourth, `G`-invariance of the closure of a `(𝔤_ℂ, K)`-submodule (Knapp
1986, Theorem 8.9), is in `Langlands.Representation.RealReductive.HarishChandraClosure`.
Knapp works with a linear connected reductive group and an admissible representation on a
Hilbert space: `K` acts by unitary operators and every `K`-type occurs with finite
multiplicity (printed p. 207). He uses the orthogonality of the `K`-types. Here `V` is only
Fréchet, and `K`-finite vectors are reached by averaging over `K` against continuous weights
(`Langlands.Analysis.CompactGroupAverage`).

## Smooth vectors (section `Smooth`)

- `hasLieDerivativeFrechet_zero`, `HasLieDerivativeFrechet.add`,
  `HasLieDerivativeFrechet.const_smul`: the derivative along `X` (`HasLieDerivativeFrechet`) is
  linear in the vector.
- `le_smoothVectorsFrechet`: if every vector `v` of a subspace `P` has, for every `X`, a
  derivative along `X` that again lies in `P`, then `P` consists of smooth vectors
  (`smoothVectorsFrechet`). All iterated derivatives exist by induction on the word of Lie
  algebra elements.
- `exists_hasLieDerivativeFrechet_of_mem_span`: if the generators of a span have their
  derivatives in the span, so do all vectors of the span.

## Part (i) (section `KFinite`)

`kFiniteVectors_le_smoothVectorsFrechet`: if `π` is admissible for `K` (`IsAdmissibleLC`),
every `K`-finite vector is smooth.

Proof. Embed `G` in the units of `𝔸`, with Haar measure `μ` on `G` (locally compact, as a
closed subgroup of `𝔸ˣ`) and normalised Haar measure on `K`. Let `S` be the span of the
Gårding vectors `π(F) w = ∫_G F(g) π(g) w dg` for test functions `F` on `𝔸` supported in
`𝔸ˣ`, and `P` the span of their `K`-averages `∫_K c(k) π(k) π(F) w dk` with `c` continuous.

1. `S` is dense in `V` (`mem_closure_gardingVector`, Gårding's approximation).
2. `K`-averages of vectors of `S` lie in `P` by linearity of the average.
3. A `K`-finite vector lying in the closure of `S` lies in `P`
   (`mem_of_isOrbitFinite_of_mem_closure`). This is where admissibility enters: the averaging
   operators that reproduce a `K`-finite vector have finite-dimensional range.
4. Every generator of `P` has, along every `X`, a derivative that is a finite sum of generators of
   `P` (`tendsto_compactAverage_gardingVector`: the derivative of an average of a Gårding
   vector is a sum of averages of Gårding vectors of the derivatives `leftDeriv` of the test
   function). By `exists_hasLieDerivativeFrechet_of_mem_span` and `le_smoothVectorsFrechet`,
   `P` consists of smooth vectors.

## Subspaces (section `Subspaces`)

- `harishChandraSpace_eq_kFiniteVectors`: for admissible `π`, `harishChandraSpace R π`
  (the `K`-finite smooth vectors) is the space of `K`-finite vectors.
- `t2Space_group`: `G` is Hausdorff, as it embeds in `𝔸ˣ`.
- `continuous_action_maximalCompact`: the action of `K` on `V` is jointly continuous.
- `finiteDimensional_intertwinersOf`: for admissible `π` and every continuous matrix
  representation `τ` of `K`, the space `intertwinersOf` of intertwiners from `τ` into the
  restriction of `π` to `K` is finite-dimensional; this is admissibility in the form used by
  the averaging lemmas of `Langlands.Analysis.CompactGroupAverage`.
- `exists_isLeftFinite_ne`, `exists_isLeftFinite_ne_maximalCompact`: left-finite continuous
  functions separate the points of `K`. The functions `k ↦ ℓ(j k)`, for an injective
  continuous homomorphism `j` into a finite-dimensional normed algebra and linear functionals
  `ℓ`, separate points, and their left translates lie in the span of the finitely many
  coordinate functions.
- `topologicalClosure_inf_kFiniteVectors` (density; Knapp 1986, printed p. 212, the paragraph
  preceding Theorem 8.9 and the proof of Corollary 8.10): a closed `G`-invariant subspace `W`
  is the closure of its `K`-finite vectors. This is
  `mem_closure_isOrbitFinite` (approximation of `w` by averages `∫ c(k) π(k) w dk` with
  left-finite `c`, which are `K`-finite).
- `topologicalClosure_inf_kFiniteVectors_of_le` (the equality `Ū₀ ∩ V₀ = U₀` in the statement
  of Knapp 1986, Corollary 8.10): for admissible `π`, a `K`-stable subspace `U` of `K`-finite vectors satisfies
  `closure U ∩ V_K = U`. A `K`-finite vector `x` of the closure lies in `U` by
  `mem_of_isOrbitFinite_of_mem_closure` with `S = P = U`: the average of a vector `y` of `U`
  lies in the finite-dimensional, hence closed, span of the orbit of `y`, which is contained in
  `U` (`compactAverage_mem`).
- `harishChandra_comap_invariant` (Knapp 1986, printed p. 212, the paragraph preceding
  Theorem 8.9 and the proof of Corollary 8.10, where `𝔤`-invariance of `U ∩ V₀` is derived
  from Proposition 8.5): for a Harish-Chandra module
  `(ρ, dπ)` of `π` (`IsHarishChandraModuleOf`) and a closed `G`-invariant `W`, the preimage
  `ι⁻¹ W` of `W` in the Harish-Chandra space is stable under every `ρ k` and every `dπ X`. For
  `ρ k` this is `ρ k x = π(k) x`; for `dπ (z ⊗ Y)` it is `z` times the derivative of `x`
  along `Y`, a limit of the difference quotients `t⁻¹ (π(exp tY) x − x) ∈ W`, so it lies in
  the closed `W`. Elements of `𝔤_ℂ = ℂ ⊗ 𝔤` are handled by induction on tensors.
