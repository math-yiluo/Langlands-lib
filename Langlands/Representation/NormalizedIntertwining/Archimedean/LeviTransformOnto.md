# Lemmas for the surjectivity of the Levi product transform

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformOnto`.

Notation as in `LeviTransformInduced`: `B` is a block shape of `N` with blocks of sizes
`N_1, …, N_m`, Levi `M = ∏_i GL_{N_i}(F)`, block embedding `ι`, `K = unitaryCompact F N`,
`K_i = unitaryCompact F N_i`, `K_M = ∏_i K_i`, `δ_s = inducingCharacter B s` and
`slice B s f g (m) = δ_s(m)⁻¹ f(ι(m) g)`. The coordinates of `F^N` are indexed by the pairs
`(i, c)` with `c < N_i` through `B.indexEquiv` (`B.index i c` is the coordinate of `(i, c)`).
The principal-series character of `GL_N(F)` for characters `χ_0, …, χ_{N-1}` of `Fˣ` is
`principalSeriesCharacter F N χ a = ∏_l χ_l(a_l) |a_l|_F^{(N-1)/2 - l}`, with
`|x|_F = ‖x‖^{[F:ℝ]}`. The grid average `gridAverage S et μK ψ m` of module `LeviGridAverage` is
`∫_{K_M} ∑_{p ∈ ∏_i S_i} ψ(p k⁻¹) ∏_i et_{i,p_i}(m_i k_i) dμK(k)`.

The module collects the lemmas used by `LeviTransformSurjective` to prove that the Levi product
transform maps the Borel induction onto the block induction (the "onto" half of the Library
proposition `InducedDistributionQuotientFor`).

## Main statements

Characters of the coordinates.

- `blockHalfExponent_singletons p`: the half-modulus exponent of the coordinate `p` of the
  Borel subgroup of `GL_N` is `(N - 1)/2 - p`.
- `twistedCoordinateCharacter B χ s l`: for characters `χ_{i,a}` of `Fˣ` attached to the blocks,
  the character `χ''_l = χ_{i,a} |·|_F^{s_i}` of the coordinate `l = (i, a)`, and `1` for
  `l ≥ N`; `twistedCoordinateCharacter_index` evaluates it at `B.index j c`.
- `continuous_normPow_cpow z`, `normPow_cpow_mul z x y`: `x ↦ |x|_F^z` is continuous and
  multiplicative on `Fˣ`.
- `twistedCoordinateCharacter_spec hχ s l`: if every `χ_{i,a}` is continuous, unital and
  multiplicative, so is every `χ''_l`.
- `inducingCharacter_diagonal_eq_one s e he`: `δ_s` is `1` on Levi elements whose blocks are
  diagonal with entries of absolute value one.
- `principalSeriesCharacter_twisted χ s e`: for diagonal blocks `d = (diag(e_j))_j`, the
  principal-series character of `χ''` at the diagonal element of `GL_N(F)` with entries `e_j`
  is `δ_s(d) · ∏_j principalSeriesCharacter F N_j χ_j (e_j)`.
- `characterInducingMultiplier_singletonLevi_twisted χt χ hχχ s a`: if the characters `χt_p` of
  `GL_1(F)` satisfy `χt_{(l,c)}(x) = χ_{l,c}(x)` (hypothesis `hχχ`), the character of the Borel
  induction of `χt` with the parameter `p ↦ s_{block(p)}` at the diagonal element `diag(a)` is
  `principalSeriesCharacter F N χ'' a`.

Diagonal unitary elements.

- `norm_eq_one_of_diagonal_mem_unitaryGroup a t ht l`: the diagonal entries of a diagonal
  unitary matrix have absolute value one.
- `diagonalUnits_mem_unitaryCompact e he`: a diagonal matrix with entries of absolute value one
  lies in `unitaryCompact F n`.

The grid average of the slices. Here `S_i` are finite subsets of `GL_{N_i}(F)`,
`et_{i,x}` functions on `GL_{N_i}(F)` and `μK` a measure on `K_M`.

- `continuous_gridAverage_slice s hfc hetc`: for continuous `f` and continuous `et_{i,x}` and
  finite `μK`, `κ ↦ gridAverage S et μK (slice B s f κ) 1` is continuous on `K`.
- `finiteDimensional_gridAverage_slice hetc hf`: for `f ∈ I(π, s)_K`, the right translates of
  `κ ↦ gridAverage S et μK (slice B s f κ) 1` by `K` span a finite-dimensional space.
- `gridAverage_slice_diagonal_mul χ het s f e he g`: if every `et_{i,x}` lies in the principal
  series of `GL_{N_i}(F)` for the characters `χ_i` and `μK` is left invariant, then for diagonal
  blocks `d = (diag(e_j))_j` with entries of absolute value one,
  `gridAverage (slice B s f (ι(d) g)) 1 = (∏_j principalSeriesCharacter F N_j χ_j (e_j)) ·
  gridAverage (slice B s f g) 1`.
- `slice_eq_gridAverage χt χ hχt hχχ het s f hf'' hval hκ m`: if `f''` lies in the K-finite Borel
  induction `I(πt, s̃)_K` of singleton blocks with characters `χt` (hypothesis `hχt`) and
  parameter `s̃ = s ∘ coordinateBlock`, and `f''(κ) = gridAverage (slice B s f κ) 1` for all
  `κ ∈ K`, then `slice B s f'' κ (m) = gridAverage (slice B s f κ) m` for every `κ ∈ K` and
  every Levi element `m`.

The Levi product transform on slices. Here `Q = leviDistributionTransform B D c ν` and
`T_i = distributionTransform F (D i) (c i) (ν i)`.

- `slice_leviDistributionTransform_eq D c ν hD hν s hh hκ a w hw hsum m`: if the words `D i j`
  consist of skew-Hermitian matrices, the measures `ν i j` are finite, `h` is smooth, `κ ∈ K`, and
  `slice B s h κ (m) = ∑_t a_t ∏_i w_{t,i}(m_i)` for smooth `w_{t,i}` and a finite index type,
  then `slice B s (Q h) κ (m) = ∑_t a_t ∏_i T_i(w_{t,i})(m_i)`.

## Proofs

`blockHalfExponent_singletons` evaluates the Library formula for the half-modulus exponent
(`blockHalfExponent_eq_rank`) with blocks of size one. `twistedCoordinateCharacter_spec`
combines the hypotheses on `χ_{i,a}` with `normPow_cpow_mul`, which is
`(rs)^z = r^z s^z` for nonnegative reals (`Complex.mul_cpow_ofReal_nonneg`).

`principalSeriesCharacter_twisted`. Both sides are products over the coordinates; reindexing
`Fin N` by the pairs `(j, c)` (`B.indexEquiv`, `Fintype.prod_sigma`) reduces it to one
coordinate. There the exponent of `|e_{j,c}|_F` on the left is `s_j + (N-1)/2 - B.index j c`,
and on the right `s_j + ρ_j` from `δ_s` (`normalizedDeterminantAbs_diagonalUnits`) plus
`(N_j - 1)/2 - c` from the principal series of the block; they agree by
`blockHalfExponent_singletons` and `blockHalfExponent_singletons_index`, and `Complex.cpow_add`
splits the powers. `characterInducingMultiplier_singletonLevi_twisted` is the same reindexing
applied to the Library formula `characterInducingMultiplier_singletonLevi`, with
`coordinateBlock (B.index j c) = j` and `hχχ`.

`norm_eq_one_of_diagonal_mem_unitaryGroup` reads the diagonal entry of `t* t = 1`;
`diagonalUnits_mem_unitaryCompact` checks `diag(e)* diag(e) = 1` entrywise.

`continuous_gridAverage_slice`. Moving the factor `δ_s(p k⁻¹)⁻¹` out (`δ_s` is multiplicative and
trivial on `K_M`, `PrincipalSeries.inducingCharacter_mul_unitary`) writes the integrand as a
function of `(κ, k)` that is jointly continuous; the parametric integral over the compact group
`K_M` is continuous (`continuous_parametric_integral_of_continuous`).

`finiteDimensional_gridAverage_slice`. The map `h ↦ (κ ↦ gridAverage (slice B s h κ) 1)` is
linear on the covariant functions (`gridAverage_add`, `gridAverage_smul`, with integrability from
`integrable_gridIntegrand`), and it sends the right translate of `f` by `k ∈ K` to the right
translate of `κ ↦ gridAverage (slice B s f κ) 1` by `k`. Hence the span of these translates lies
in the image of the finite-dimensional span of the right translates of `f`.

`gridAverage_slice_diagonal_mul`. The element `d` lies in `K_M`, so
`slice B s f (ι(d) g) = slice B s f g (· d)` (`PrincipalSeries.slice_mul_unitary`); left
invariance of `μK` turns the right translation into evaluation at `d`
(`gridAverage_mul_compact`), and `gridAverage_diagonal_unipotent_mul` evaluates the grid average
at `d` using the principal-series covariance of the `et_{i,x}`.

`slice_eq_gridAverage`. Decompose each block `m_i = diag(a_i) u_i k_i` with `u_i` upper
unipotent and `k_i ∈ K_i` (`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`)
and write `k = (k_i)_i`. At `k`, both sides equal `f''(ι(k) κ)`: on the left by
`PrincipalSeries.slice_mul_unitary` and `δ_s(1) = 1`, on the right by `hval` at `ι(k) κ ∈ K` and
`gridAverage_mul_compact`. Under left multiplication by `diag(a) u`, the left side is multiplied
by `δ_s(diag(a))⁻¹` times the Borel character at `diag(a)` (`slice_diagonal_unipotent_mul`),
which is `∏_j principalSeriesCharacter F N_j χ_j (a_j)` by
`characterInducingMultiplier_singletonLevi_twisted` and `principalSeriesCharacter_twisted`; the
right side is multiplied by the same factor (`gridAverage_diagonal_unipotent_mul`).

`slice_leviDistributionTransform_eq`. The slice at `κ` is the restriction to the Levi of the
right translate by `κ` of the flattened function (`slice_eq_flat`). The Levi product transform
commutes with right translation and with flattening (`leviDistributionTransform_rightTranslation`,
`leviDistributionTransform_flat`, which uses `hD`), and on a function whose restriction to the
Levi is a finite sum of products of smooth block functions it acts on the restriction by the
products of the block transforms (`leviDistributionTransform_leviEmbedding`, which uses `hν`).
