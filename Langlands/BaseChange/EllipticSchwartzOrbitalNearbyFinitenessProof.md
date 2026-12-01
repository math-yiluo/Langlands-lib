# Finite orbital integrals of the Schwartz majorant near a regular elliptic element: proof

The module `Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessProof` proves
`Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessStatement` (module
`Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessStatement`) as the theorem
`Langlands.BaseChange.ellipticSchwartzOrbitalNearbyFiniteness`, at its universe parameter `u`,
with no added hypothesis.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `0 < n`, `G = GL_n(F)` with
center `Z`, `Ξ_minor = minorSphericalWeight F n` and `σ = matrixHeight F n` (module
`Langlands.BaseChange.GeneralLinearSchwartzWeights`). For every Haar measure `μ` on `G / Z` and
every regular elliptic `γ` there is `r` such that every open `U ∋ γ` contains an `x` with

  `∫⁻_{G/Z} Ξ_minor(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r) dμ(gZ) < ∞`,

the integrand being evaluated at the representative `Quotient.out q` of `q = gZ`. The sources
are Clozel 1991, §2, and Silberger 1979, §4.7 (see the Markdown of the statement).

## Route

Silberger proves the corresponding convergence through Theorem 4.7.1, `∫_K φ_e(x k) dk ≼ Ξ(x)`,
whose proof uses the Steinberg character. The Lean proof does not follow that route. It uses
three facts about `GL_n`:

1. `Ξ_minor ≤ Ξ`, where `Ξ = rationalXi` is Waldspurger's spherical function on the rational
   points of `GL_n` (`minorSphericalWeight_le_rationalXi`, module
   `Langlands.BaseChange.GeneralLinearMinorWeightBound`);
2. Harish-Chandra's compactness estimate in the quantitative form
   `1 + σ(g) ≤ D (1 + σ(g x g⁻¹))` for `0 ≤ ord(det g) < n` and `x` in a compact set of elements
   with irreducible characteristic polynomials (`exists_one_add_matrixHeight_le_conj`, module
   `Langlands.BaseChange.EllipticConjugationHeightBound`);
3. the square integrability `∫_G Ξ(h)² (1 + σ(h))^(-d) dh < ∞` for some `d`
   (`rationalXiSquareIntegrable_of_upperBound` applied to `rationalXiUpperBound`, Waldspurger
   II.1.5).

and it shows that the orbital integrals are finite on average over a small compact open set
`W ∋ γ` of elliptic elements: averaging `Ξ(h y h⁻¹)` over `y` in the bi-`K`-invariant set
`K W K` gives `Ξ(h) Ξ(h⁻¹) ∫_{KWK} Ξ` by the functional equation of `Ξ` (Waldspurger, Lemma
II.1.3), and `Ξ(h⁻¹) = Ξ(h)`.

## Results

- `rpow_neg_le_mul_rpow_neg_of_le_mul`: if `a ≤ D b` with `a, D > 0` and `r ≥ 0`, then
  `b^(-r) ≤ D^r a^(-r)`.
- `lintegral_windowMeasure_conj_le`: for a measure `m` on `G` and `f ≥ 0`,
  `∫⁻_{G/Z} f(q.out · x · q.out⁻¹) d(windowMeasure F n m)(q) ≤
  ∫⁻_{0 ≤ ord(det g) < n} f(g x g⁻¹) dm(g)`. Here `windowMeasure F n m` is the image in `G / Z`
  of `m` restricted to the window `degreeWindow (determinantOrder F n) n 0`
  (module `Langlands.BaseChange.CentralQuotientWindowMeasure`).
- `exists_lintegral_windowMeasure_ne_top`: let `K` be a compact open subgroup of the rational
  points `H` of `GL_n` forming an Iwasawa pair with the upper triangular group, whose elements
  have entries of absolute value at most `1`, with `Ξ(g⁻¹) = Ξ(g)`; let `m` be a Haar measure on
  `H` invariant on both sides, and `r ≥ 0` with `∫_H Ξ² (1 + σ)^(-r) dm < ∞`. Then every nonempty
  compact open set `W ⊆ G` of elements with irreducible characteristic polynomial contains an
  `x` at which the integral of `Ξ_minor(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r)` over `G / Z`, against the
  window measure of the image of `m` in `G`, is finite.
- `ellipticSchwartzOrbitalNearbyFiniteness`: the target statement.

The lemma `rationalHeight_id_eq_matrixHeight` in `GeneralLinearRationalMatrixHeight`
identifies the height `rationalHeight (𝟙 𝔾)` of the identity representation with
`matrixHeight F n` along `eG = GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F`.

## Proofs

**Window lemma.** `windowMeasure F n m` is the image of `m` restricted to the window under
`G → G / Z`, so `lintegral_map_le` bounds the integral over `G / Z` by the integral over the
window of `f(q.out x q.out⁻¹)` at `q = gZ`. By `QuotientGroup.mk_out_eq_mul`, `(gZ).out = g z`
with `z` central, and `(g z) x (g z)⁻¹ = g x g⁻¹`.

**Core lemma** (`exists_lintegral_windowMeasure_ne_top`). Write `S(h) = (1 + σ(h))^(-r)`,
`W_H = eG⁻¹(W)` and `win_H` for the preimage of the window. Let `I(x)` be the integral over
`G / Z` in the conclusion.

- *Pointwise bound.* For `y ∈ W_H` and `h ∈ win_H`,
  `Ξ_minor(h y h⁻¹) (1 + σ(h y h⁻¹))^(-r) ≤ D^r Ξ(h y h⁻¹) S(h)`, from `Ξ_minor ≤ Ξ` and from
  `1 + σ(h) ≤ D (1 + σ(h y h⁻¹))` through `rpow_neg_le_mul_rpow_neg_of_le_mul`.
- *Each orbital integral.* By the window lemma and the change of variables along `eG`,
  `I(eG y) ≤ D^r ∫_{win_H} Ξ(h y h⁻¹) S(h) dm(h)` for `y ∈ W_H`.
- *The bi-`K`-invariant hull.* Let `C = {y : k₁ y k₂ ∈ W_H for some k₁, k₂ ∈ K}`. It is open,
  contains `W_H`, satisfies `K C = C = C K`, and lies in the compact image of `K × W_H × K` under
  `(k₁, y, k₂) ↦ k₁⁻¹ y k₂⁻¹`; since `Ξ` is continuous, `M = ∫_C Ξ dm < ∞`. By
  `setLIntegral_ofReal_mul_mul_eq` (module `Langlands.BaseChange.SphericalBiInvariantAverage`)
  with the functional equation `integral_rationalXi_mul_mul` and `Ξ(h⁻¹) = Ξ(h)`,
  `∫_C Ξ(h y h⁻¹) S(h) dm(y) = M Ξ(h)² S(h)`.
- *Average over `W`.* Integrating the bound on `I(eG y)` over `y ∈ W_H`, exchanging the
  integrals (`lintegral_lintegral_swap`, the integrand being continuous) and enlarging `W_H` to
  `C`,
  `∫_{W_H} I(eG y) dm(y) ≤ D^r M ∫_H Ξ(h)² S(h) dm(h) < ∞`.
- *Conclusion.* If `I(x) = ∞` for every `x ∈ W`, the left side would be `∞ · m(W_H) = ∞`,
  because `W_H` is open and nonempty and so has positive Haar measure. Hence `I(x) < ∞` for some
  `x ∈ W`.

**Main theorem.** Set `H = 𝔾(F)` for `𝔾 = GL_n` over `F`, with its diagonal torus and the
cocharacter `GL.upperCocharacter F n`, whose coordinates are strictly decreasing, so that the
minimal standard parabolic is the upper triangular group.

- `generalLinearPacketCompact` gives the compact open subgroup `K` of integral points of the
  standard integral model of `GL_n`, with the hypotheses of the Cartan decomposition used by the
  square integrability theorem; `generalLinearIntegralCompact` gives the Iwasawa decomposition
  `H = P₀(F) K`. The elements of `K` have integral entries
  (`entryNorm_le_one_of_mem_standardIntegralModel`), and `Ξ(g⁻¹) = Ξ(g)` by `rationalXi_inv` (Waldspurger, Lemma II.1.4).
- `m = Measure.haar` on `H` is right invariant as well, because the modular character of `H` is
  trivial (`map_mul_right_eq_modularCharacter_smul`, `rationalPoints_modularCharacter_eq_one`
  for the connected reductive group `GL_n`).
- `rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound`, applied to `GL_n`, the
  identity representation (whose height is `σ`) and `m`, gives `d : ℕ` with
  `∫_H Ξ² (1 + σ)^(-d) dm < ∞`; the theorem is proved with `r = d`.
- Given an open `U ∋ γ`, the set `U ∩ {regular elliptic}` is open (`regularEllipticOpen`), so it
  contains `γ L` for a compact open subgroup `L` of `G`
  (`LocalFieldTopology.generalLinear_compactOpen`). The core lemma applied to the nonempty compact
  open set `W = γ L`, whose elements are regular elliptic and so have irreducible characteristic
  polynomials, gives `x ∈ W ⊆ U` with a finite integral for the window measure of the image of
  `m`.
- That window measure is a Haar measure on `G / Z` (`windowMeasure_isHaarMeasure`), so the given
  `μ` is a constant multiple of it (`Measure.isMulLeftInvariant_eq_smul`), and the integral
  against `μ` is finite as well.
