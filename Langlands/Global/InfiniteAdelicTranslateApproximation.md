# Polynomial translate approximation on the infinite adelic point group

Lean module: `Langlands.Global.InfiniteAdelicTranslateApproximation`, namespace
`Langlands.Global.InfiniteAdelicGroupPoints`.

Let `F` be a number field (in `Type`) and `G` a group scheme over `F` whose underlying scheme is
affine. Write `G(F ⊗ ℝ)` for `InfiniteAdelicGroupPoints F G`. It carries the Library's charted
space `smoothChartedSpace F G hsmooth`, modelled on `smoothModel F d = Π_v (Fin d → F_v)`. Here
each completion `F_v` at an infinite place has the `RCLike` structure
`InfinitePlaceGroupPoints.completionRCLike F v`. The module makes this `RCLike` structure a local
instance.

## Main result

`exists_translateApproximation` assumes the following.

- `G` is connected reductive (`hG : IsConnectedReductive G`) and smooth of relative dimension
  `d` (`hsmooth`).
- `K` is a subgroup of `G(F ⊗ ℝ)` with `IsCompact (K : Set _)`.
- `f : G(F ⊗ ℝ) → ℂ` is `C^∞` for the Library atlas and has compact support.
- `G(F ⊗ ℝ)` carries a measurable space in which open sets are measurable.

Under these hypotheses there is an exponent `e : ℕ` with the following property. For every
`r : ℕ` there are constants `B, C ≥ 0`, a compact set `S`, functions `a n : G(F ⊗ ℝ) → ℂ` and
complex subspaces `E n` of `K → ℂ` such that, for all `n`:

- `a n` is measurable and equals `f` outside `S`;
- `‖f y - a n y‖ ≤ C / (n + 1) ^ r` for every `y`;
- `E n` is finite-dimensional, with `finrank (E n) ≤ B (n + 1) ^ e`;
- for every `y`, the function `k ↦ a n (k⁻¹ * y)` on `K` lies in `E n`.

The exponent `e` depends only on `G` and the chosen coordinates, not on `r`.

This is the archimedean form of the usual argument that a smooth compactly supported test
function is approximated, uniformly and rapidly, by functions whose translates under a compact
group span spaces of polynomially bounded dimension. Here the approximants are polynomials in
matrix coefficients, cut off to a compact set.

## Coordinates

For every infinite place `v`, fix a closed matrix representation `ρ v` of the base change
`G_v = InfinitePlaceGroupPoints.completionBaseChange F G v`. For a connected reductive `G` such
representations exist by `affineLinearEmbeddingStatement`. Then:

- `realizationValues F G ρ g v s` is the matrix entry (`s = .entry i j`) or inverse-matrix entry
  (`s = .inverseEntry i j`) of `InfinitePlaceGroupPoints.realizationMatrix F G v (ρ v)` at the
  `v`-component `atPlace F G v g`.
- `RealizationIndex F N` is the finite index type of triples `(v, s, b)`.
  `realizationCoordinates F G ρ g` is the real part (`b = false`) or imaginary part (`b = true`)
  of the corresponding realization value.
- `recombine F v s` is the real-linear map that recovers a realization value from its two real
  coordinates. `recombine_realizationCoordinates` records that it does so.

Proved properties:

- `realizationValues_inv_mul`: the realization values of `k⁻¹ * y` are the matrix products
  `(ρ(k)⁻¹ ρ(y))_{ij}` and `(ρ(y)⁻¹ ρ(k))_{ij}`.
- `exists_linearMap_realizationValues_inv_mul` and
  `exists_mvPolynomial_realizationCoordinates_inv_mul`: for fixed `y`, every real coordinate of
  `k⁻¹ * y` is a complex polynomial of total degree at most one in the real coordinates of `k`.
- `isClosedEmbedding_realizationMatrix`: each realization is a closed embedding. It composes
  `MatrixRepresentation.isClosedEmbedding_affineMatrix` with the base-change homeomorphism
  `InfinitePlaceGroupPoints.completionBaseChangeHomeomorph`.
- `continuous_realizationCoordinates` and `isEmbedding_realizationCoordinates`: the coordinates
  form a topological embedding of `G(F ⊗ ℝ)` into a finite-dimensional real vector space.
- `exists_chartFormula`: take any point `y`. There is an open set `W` of coordinate vectors and a
  map `Ψ`, smooth on `W`, such that the Library chart at `y` equals `Ψ` applied to the
  coordinates on the whole chart source, with the coordinates of the source inside `W`.

## Proofs

*Translation.* `R_v = realizationMatrix F G v (ρ v)` and `atPlace F G v` are group
homomorphisms. So `R_v(k⁻¹ y) = R_v(k)⁻¹ R_v(y)`, and the inverse of this matrix is
`R_v(y)⁻¹ R_v(k)`. Hence for fixed `y` each entry is a linear combination, with coefficients in
`F_v`, of realization values of `k`. Each such value is `recombine` applied to the coordinates of
`k`, so the entry is a real-linear function of those coordinates. Its real and imaginary parts are
real-linear functionals. A real-linear functional `u` on `M → ℝ` equals the polynomial
`∑ m, u(e_m) X_m` of total degree at most one. This is the private lemma
`exists_mvPolynomial_of_linearMap`, which uses `LinearMap.pi_apply_eq_sum_univ`.

*Embedding.* The map `x ↦ (v ↦ (matrix of recombined entries, op of matrix of recombined
inverse entries))` is continuous. Composed with the coordinates, it gives
`g ↦ (v ↦ Units.embedProduct (R_v (atPlace F G v g)))`. This is an embedding: it is the product
over `v` of the embeddings `Units.embedProduct ∘ R_v`, composed with the homeomorphism
`completions F G`. By `IsEmbedding.of_comp`, the coordinates are an embedding. Continuity holds
because each coordinate is the real or imaginary part of a matrix entry of `R_v` or `R_v⁻¹`.

*Chart formula.* The Library chart at `y` sends `w` to the family over `v` of the regular charts
`placeRegularChart F G hsmooth v (atPlace F G v y)`, evaluated at the base-changed points
(`extChartAt_apply`, `mem_extChartAt_source_iff`). On its source, each regular chart is a
quotient `numerator_k / denominator_k` of regular functions, and the denominator does not vanish
there (`RegularChart.apply_eq`, `RegularChart.denominator_ne_zero`). By
`regularEvaluation_affineBaseChangePointHomeomorph`, evaluating a regular function of `G_v` at
the base-changed point is `affinePointEvaluation`. By
`MatrixRepresentation.exists_polynomial_affinePointEvaluation`, it is a fixed polynomial `P` in
the entries and inverse entries of `ρ v`. So `P` composed with `recombine` is a polynomial
function of the coordinates, smooth by the private lemma `contDiff_aeval`. Take for `W` the set
where all denominator polynomials are nonzero, and for `Ψ` the quotient of the numerator and
denominator polynomials.

*Main result.* Choose `ρ` as above, which needs the affineness and smoothness of each `G_v`
(`InfinitePlaceGroupPoints.isConnectedReductive_completionBaseChange`). The coordinates are an
embedding into a Hausdorff space, so `G(F ⊗ ℝ)` is Hausdorff. The chart formula and
`Langlands.Analysis.exists_contDiff_extension_of_chartFormula` give a smooth `Φ` on the
coordinate space with `f = Φ ∘ coordinates`. Let `S = K · tsupport f`. It is compact, being the
image of `K × tsupport f` under multiplication. It is invariant under `y ↦ k⁻¹ y` for `k ∈ K`,
and `f` vanishes outside it. Now apply `Langlands.Analysis.exists_polynomialTranslateApproximation`
to the action `(k, y) ↦ k⁻¹ y` of `K`. Its inputs are the coordinates, the coordinates of `k` as
parameters, the degree bound one from the translation step, `Φ`, and `S`. The conclusion is
exactly the main result.
