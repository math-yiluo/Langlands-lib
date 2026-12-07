# The Levi product transform maps the Borel induction onto the block induction

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformSurjective`.

Notation as in `LeviTransformOnto`. `π` is a family of blocks for the shape `B`, `πt` a family of
singleton blocks of `N`, `PS_i = principalSeries F N_i (χ i)` the principal series of
`GL_{N_i}(F)` for characters `χ_{i,0}, …, χ_{i,N_i-1}` of `Fˣ`,
`T_i = distributionTransform F (D i) (c i) (ν i)` and `Q = leviDistributionTransform B D c ν`.

## Main statement

- `exists_leviDistributionTransform_eq D c ν χt χ hKext hχ hD hν hT hsurj hχmem hχt hχχ s hf`:
  assume
  - `hKext : KExtensionFor F` (module `PrincipalSeriesKExtension`): a continuous `K`-finite
    function on the unitary group with the covariance of a principal series under the diagonal
    unitary torus extends to a `K`-finite function of that principal series;
  - `hχ`: every `χ_{i,a}` is continuous, unital and multiplicative;
  - `hD`, `hν`: the words `D i j` consist of skew-Hermitian matrices and the measures `ν i j` are
    finite;
  - `hT`: `T_i` maps the `K_i`-finite functions of `PS_i` into the K-finite functions of `π_i`;
  - `hsurj`: every K-finite function of `π_i` is `T_i` of a `K_i`-finite function of `PS_i`;
  - `hχmem`, `hχt`: the singleton block `πt p` contains the character `χt_p` of `GL_1(F)`, and
    its K-finite vectors satisfy `v(g) = χt_p(g) v(1)`;
  - `hχχ`: `χt_{(l,c)}(x) = χ_{l,c}(x)` for the coordinate `(l, c)` of the block `l`.

  Then for every `f ∈ I(π, s)_K` there is `f' ∈ I(πt, s̃)_K`, `s̃ = s ∘ coordinateBlock`, with
  `Q f' = f`. Together with `leviDistributionTransform_mem_inducedKFinite` (module
  `LeviTransformInduced`) this is the surjectivity in the Library proposition
  `InducedDistributionQuotientFor`: inducing the surjections `T_i : (PS_i)_{K_i} → (π_i)_K` in
  stages, `Ind_B^G = Ind_P^G Ind_{B∩M}^M`, gives a surjection onto `I(π, s)_K`.

## Proof

Let `f ∈ I(π, s)_K`.

1. Finite spans. The span `E` of the slices `slice B s f κ`, `κ ∈ K` (`sliceSpan`), is
   finite-dimensional (`finiteDimensional_sliceSpan`) and lies in `π_1 ⊗ ⋯ ⊗ π_m`
   (`sliceSpan_le_leviProduct`). For each block `i` the span `W_i` of the partial evaluations
   `x ↦ φ(m with m_i replaced by x)`, `φ ∈ E` (`partialSpan`), is finite-dimensional and consists
   of K-finite vectors of `π_i` (`partialSpan_le_KFinite`, since `E` is stable under right
   multiplication by `K_M`, `mulSingle_mem_sliceSpan`).
2. Interpolation in the blocks. By `exists_finset_interpolation` there are finite sets
   `S_i ⊂ GL_{N_i}(F)` and `e_{i,x} ∈ W_i` with `v(y) = ∑_{x ∈ S_i} v(x) e_{i,x}(y)` for
   `v ∈ W_i`. By `hsurj` choose `K_i`-finite `et_{i,x} ∈ PS_i` with `T_i(et_{i,x}) = e_{i,x}`.
3. Second interpolation. The sum `Et_i` of the spans of the `K_i`-translates of the `et_{i,x}`,
   `x ∈ S_i`, is a finite-dimensional subspace of `PS_i`; interpolation in `Et_i` gives finite
   `S'_i` and smooth `ε_{i,z} ∈ Et_i` with
   `et_{i,x}(y k) = ∑_{z ∈ S'_i} et_{i,x}(z k) ε_{i,z}(y)` for `k ∈ K_i`. Applying `T_i`, which is
   linear on smooth functions and commutes with right translation
   (`distributionTransform_sum`, `distributionTransform_rightTranslation`), gives
   `∑_z et_{i,x}(z k) T_i(ε_{i,z})(y) = e_{i,x}(y k)`.
4. The function on `K`. Let `μK` be the Haar probability measure of the compact group `K_M` and
   `φ(κ) = gridAverage S et μK (slice B s f κ) 1` on the unitary group. It is continuous
   (`continuous_gridAverage_slice`), its right translates span a finite-dimensional space
   (`finiteDimensional_gridAverage_slice`), and for a diagonal unitary `t = diag(a)`,
   `φ(t κ) = principalSeriesCharacter F N χ'' a · φ(κ)` with `χ'' = twistedCoordinateCharacter B χ s`:
   the entries of `a` have absolute value one (`norm_eq_one_of_diagonal_mem_unitaryGroup`), so
   `t = ι(d)` for diagonal unitary blocks `d`, and `gridAverage_slice_diagonal_mul`,
   `principalSeriesCharacter_twisted` and `inducingCharacter_diagonal_eq_one` give the factor.
5. Extension. By `hKext` (with `twistedCoordinateCharacter_spec`) there is a `K`-finite `f''` in
   the principal series of `GL_N(F)` for `χ''` with `f'' = φ` on the unitary group. It lies in
   `I(πt, s̃)_K` (`mem_inducedKFinite_of_character_covariance`, with `hχmem`): its covariance
   under the unipotent radical of the Borel subgroup is the principal-series covariance at
   `a = 1`, and its covariance under the singleton Levi is the principal-series covariance at
   `u = 1`, the two characters agreeing by `characterInducingMultiplier_singletonLevi_twisted`.
6. Slices of `f''`. By `slice_eq_gridAverage`,
   `slice B s f'' κ (m) = gridAverage (slice B s f κ) m` for `κ ∈ K`, and by `gridAverage_eq_sum`
   (step 3) this is `∑_{q ∈ ∏_i S'_i} gridAverage (slice B s f κ) q · ∏_i ε_{i,q_i}(m_i)`.
7. The transform. By `slice_leviDistributionTransform_eq`,
   `slice B s (Q f'') κ (m) = ∑_q gridAverage (slice B s f κ) q · ∏_i T_i(ε_{i,q_i})(m_i)`. The
   function `Φ(y) = slice B s f κ (y k⁻¹)` lies in `E` (`mul_compact_mem_sliceSpan`), so its
   partial evaluations lie in the `W_i` and `grid_interpolation` gives
   `Φ(y) = ∑_{p ∈ ∏_i S_i} Φ(p) ∏_i e_{i,p_i}(y_i)`. With step 3 and `μK(K_M) = 1`,
   `sum_gridAverage_mul_eq` identifies the sum with `slice B s f κ (m)`.
8. Conclusion. `Q f''` lies in `I(π, s)_K` (`leviDistributionTransform_mem_inducedKFinite`), and
   `Q f''` and `f` have the same slices at every `κ ∈ K`, so the same restriction to `K`
   (`compactRestriction`); `compactRestriction_injective` gives `Q f'' = f`.
