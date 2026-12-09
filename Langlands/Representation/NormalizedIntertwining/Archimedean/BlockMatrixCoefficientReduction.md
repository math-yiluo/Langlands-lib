# Reduction of the block matrix coefficients to unitary globalization and analyticity

This module states `BlockMatrixCoefficientReductionStatement`, the implication

```
UnitaryGlobalizationStatement.{0, 0, 0} → AnalyticMatrixCoefficientStatement.{0, 0, 0, 0}
  → BlockMatrixCoefficientStatement
```

between three propositions. This module states the implication and proves none of the three
propositions.

- `Langlands.RealReductive.UnitaryGlobalizationStatement` (module
  `Langlands.Representation.RealReductive.UnitaryGlobalizationStatement`) is Harish-Chandra's
  unitary globalization theorem for a linear real reductive group `R : RealReductiveGroup 𝔸 G`:
  a finitely generated admissible `(𝔤_ℂ, K)`-module with a positive definite `K`-invariant
  Hermitian form that is skew under `𝔤` is, through a linear isomorphism `e` carrying the form
  to the inner product, the Harish-Chandra module of a unitary representation of `G` on a
  Hilbert space, and this unitary globalization is unique up to unitary isomorphism.
- `Langlands.RealReductive.AnalyticMatrixCoefficientStatement` (module
  `Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement`) says, for a
  Fréchet representation `π` of `G` and vectors of its Harish-Chandra space that are finite
  under the centre `Z(𝔤_ℂ)` of the enveloping algebra: (a) their coefficients are real analytic,
  and (b) their coefficients are determined by the `(𝔤, K)`-module. Part (b) concerns a subspace
  `X` of the Harish-Chandra space of `π` that consists of `Z(𝔤_ℂ)`-finite vectors and is stable
  under the action `ρ` of `K` and under the derivatives `dπ(1 ⊗ Y)`, `Y ∈ 𝔤`. Let `T` be a
  linear map into the Harish-Chandra space of a second Fréchet representation `π'` with
  `T(ρ(k) w) = π'(k) T w` and `T(dπ(1 ⊗ Y) w) = dπ'(Y) T w` for every `w ∈ X`. Let `ℓ`, `ℓ'` be
  continuous functionals with `ℓ(π(k) w) = ℓ'(π'(k) T w)` for every `k ∈ K` and every `w ∈ X`.
  Then `ℓ(π(x) w) = ℓ'(π'(x) T w)` for every `x ∈ G` and every `w ∈ X`. Agreement on `K` is
  needed for every vector of the stable subspace `X`, not just for one vector: agreement on `K`
  at a single vector does not determine the coefficient on `G`.
- `BlockMatrixCoefficientStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`) asks,
  for every irreducible admissible block of `GL_n(ℝ)` and `GL_n(ℂ)` with a positive definite
  `K`-invariant form `h` skew under `𝔤𝔩_n(F)`, that (i) `h(u, ·)` be an integral `Λ_θ` over
  finitely many right `K`-orbits on the `K`-finite functions, and that these integrals,
  evaluated on right translates, be (ii) Hermitian symmetric and (iii) bounded by the norms of
  `h`, as matrix coefficients of a unitary representation are.

The two general statements quantify over the universes of the coefficient algebra `𝔸`, the
group `G` and the carrier spaces. They are taken here at universe `0`, where the general linear
groups `Langlands.GeneralLinear n F`, their matrix algebras, the spaces of `K`-finite functions
of the blocks and the space of continuous functions on `GL_n(F)` live.

## Mathematical content

The implication is internal to the Library and follows the argument given in the Markdown page
of `BlockMatrixCoefficientStatement`.

1. Property (i) needs neither hypothesis: it follows from admissibility alone, through the
   `K`-isotypic projections and point evaluations on their finite-dimensional images.
2. The block, regarded as a `(𝔤_ℂ, K)`-module for the real reductive group structure of
   `GL_n(F)` (with `K = O(n)` for `F = ℝ`, `K = U(n)` for `F = ℂ`, and Lie algebra all of
   `𝔤𝔩_n(F)`), is admissible,
   finitely generated because irreducible, and carries the invariant skew positive form `h`.
   Unitary globalization gives a unitary Hilbert representation `Π` of `GL_n(F)` and an
   isometric `(𝔤, K)`-isomorphism `e` from the block onto the smooth `K`-finite vectors of `Π`.
3. The `K`-finite functions of the block lie, by the identity map, in the Harish-Chandra space
   of the right regular representation of `GL_n(F)` on continuous functions, with the compact-open
   topology, and this embedding intertwines the actions of `K` and of the derivatives of `𝔤`.
   The orbit integral `Λ_{θ_u}` is a continuous functional on continuous functions.
4. The vectors of an admissible `(𝔤_ℂ, K)`-module are `Z(𝔤_ℂ)`-finite, because the centre
   commutes with `K` (here every `Ad(g)` fixes `Z(𝔤_ℂ)`) and so preserves each
   finite-dimensional isotypic component. Part (b) of the determination of coefficients is
   applied with `π = Π`, with `X` the whole Harish-Chandra space of `Π` (the image of `e`, which
   is stable and consists of `Z(𝔤_ℂ)`-finite vectors), with `π'` the right regular
   representation, and with `T` sending `e v` to the continuous function `v`. By step 3, `T`
   intertwines `K` and the derivatives of `𝔤` on all of `X`. Take `ℓ = ⟨e u, ·⟩` and
   `ℓ' = Λ_{θ_u}`. For every `k ∈ K` and every vector `e v` of `X`,
   `⟨e u, Π(k) e v⟩ = h(u, R(k) v) = Λ_{θ_u}(R(k) v)`, by the defining property of `θ_u` applied
   to `R(k) v`. So the coefficients agree on `K` for every vector of `X`, and part (b) gives
   `⟨e u, Π(x) e v⟩ = Λ_{θ_u}(R(x) v)` for every `x ∈ GL_n(F)` and every `v`.
5. Properties (ii) and (iii) follow: (ii) is the unitarity of `Π`, and (iii) is the
   Cauchy–Schwarz inequality `|⟨e u, Π(x) e v⟩| ≤ ‖e u‖ ‖e v‖` with `‖e u‖² = h(u, u)`.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988.
  - Lemma 6.A.4.1 and Theorem 6.A.4.2, printed pp. 220–224: existence of the unitary
    globalization for connected `G`. The `(𝔤, K)`-module there is finitely generated and
    admissible and has an invariant pre-Hilbert structure. The unitary action on the completion
    is built from the exponential series, which a Casimir estimate controls.
  - 3.4.9, printed p. 85: in a Hilbert representation in which every `K`-finite vector is
    Casimir-finite, the `K`-finite vectors are analytic. The proof uses the ellipticity of
    `C − 2 C_K`.
  - Theorem 3.4.11 with its proof, printed pp. 85–86: a unitary representation is irreducible
    if and only if it is infinitesimally irreducible, and infinitesimally equivalent irreducible
    unitary representations are unitarily equivalent. The proof extends the intertwiner and
    passes from the exponential and `K` actions to `G = K G⁰`.

  The two hypotheses are not these printed results verbatim. They are the Library's
  formulations `UnitaryGlobalizationStatement` and `AnalyticMatrixCoefficientStatement`, which
  extend these arguments to their stated scope. The first is isometric globalization with
  uniqueness for a linear real reductive group `RealReductiveGroup 𝔸 G`. The second is the
  determination of coefficients for Fréchet representations on a stable subspace `X`. Their own
  pages compare them with the sources. The implication itself is not stated in this form in the
  literature.
