# Spherical sections of a split chart on Iwasawa representatives

Let `c` be an unramified chart of size `r + 1` above a prime `p` at which every place of `E`
splits in `K`. The module `KottwitzSplitChartCoordinates` identifies `G(ℚ_p)` with
`Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)` (`baseCoordinates`), and the module
`KottwitzSplitChartMeasureNormalization` puts on this product the product `baseProductHaar` of
the normalized spherical Haar measures, which gives the hyperspecial level volume one.

A continuous, compactly supported function on `G(ℚ_p)` that is bi-invariant under the level is
determined, among such functions, by its integrals against the products of normalized spherical
sections of the factors (module `SphericalSeparation`). This module computes those integrals for the spherical Hecke functions of
the chart, and in particular for the base change `f_j = B.hom φ_j` of a spherical base change
datum `B` (`SphericalBaseChange`). The answer is a weighted sum of Hecke coefficients, the weight
of a coset being a product of section values on its Iwasawa representative.

## Statements

- `sphericalSectionWeight q z ν = √q^{-ρ(ν)} · Π_k z_k^{ν_k}`, where
  `ρ(ν) = regularElementaryRho ν = Σ_{i<j} (ν_i - ν_j)`. By
  `sphericalPrincipalSeriesSection_of_isUpperTriangular` this is the value of the normalized
  spherical section of `GL_{r+1}(F)` at parameter `z` on an upper triangular matrix whose diagonal
  entries have orders `ν`, when `q` is the residue cardinality of `F`.
  - `regularElementaryRho` is additive (`regularElementaryRho_add`, `_zero`, `_sum`, `_nsmul`).
  - So the weight turns sums of exponents into products (`sphericalSectionWeight_add`, `_zero`,
    `_sum`, for `q > 0`).
  - `sphericalSectionWeight_nsmul`:
    `sphericalSectionWeight q z (d • ν) = sphericalSectionWeight (q^d) (z^d) ν`, using
    `√(q^d) = √q^d` (`sqrt_natCast_pow`).
- Cocharacter exponents (module `KottwitzMinusculeSupport`, `labelledExponent`):
  - `cocharExtend` is additive (`cocharExtend_add`, `cocharExtend_sum`).
  - `cocharExtend_cocharPullback`: it moves along the permutation under `cocharPullback`.
  - `labelledExponent_cocharPullback_pow`: the labelled exponents of the pullback of `a` by the
    `u`-th power of the Frobenius CM permutation, at a label `i`, are those of `a` at
    `Frob^u(i)`.
  - `labelledExponent_normCochar`: the labelled exponents of the norm
    `normCochar n (frobeniusCMPerm hΦ θ) f a` at `i` are
    `Σ_{u < f} labelledExponent a (Frob^u(i))`.
  - `normCochar_fst`: the multiplier exponent of the norm is `f · a.1`.
- `SphericalBaseChange.mapDomain_baseExponent`: for every spherical Hecke element `f` of the
  extension level, the pushforward of the coefficients of `B.hom f` along the base Iwasawa
  exponents equals the pushforward of the coefficients of `f` along the norms of the extension
  Iwasawa exponents. The proof evaluates the defining identity `B.satake_eq` at each cocharacter
  (`grouped_coefficients_apply` in [KottwitzSatakeCoefficients](KottwitzSatakeCoefficients.md)). The normalizing powers of `√p` on the two sides agree by
  `twoRhoPairing_normCochar`, and cancel. `SphericalBaseChange.sum_hom_weight` restates it for
  weighted sums: `Σ_q (B.hom f)(q) W(exp q) = Σ_q f(q) W(N(exp' q))` for every weight `W`
  (via `sum_weighted_mapDomain`).
- `ord_prime_zpow`: in a `p`-adic field with ramification index one, `ord(p^k) = k`.
- `baseCoordinates_iwasawa_fst`: if `t` is a cocharacter point for `a` and `u` is upper
  unipotent (`IsCocharacterPoint`, `IsUpperUnipotent`, for the embedding of `ℚ_p`), then at each
  upper place `w` the coordinate of `t u` is upper triangular with diagonal entries
  `p^{labelledExponent a ℓ_w k}`, where `ℓ_w = placeLabel p θ w` is the chosen label of `w`. The
  coordinate mapped by the place embedding `placeLabelAlgHom` is the geometric chart of `t u` at
  `ℓ_w` (`baseCoordinates_fst_map`, from `chartEquiv_map_labelAlgHom`). That chart is the
  diagonal matrix of `t` times the unipotent matrix of `u`, and the place embedding is
  injective. `baseCoordinates_iwasawa_snd`: the multiplier coordinate of `t u` is `p^{a.1}`.
- `splitBaseSection r z z₁ x = (Π_w Φ_{z_w}(x_w)) · Φ_{z₁}(x₁)`, the product of the normalized
  spherical sections `sphericalPrincipalSeriesSection` of the factors. It is right invariant
  under the product of the spherical subgroups (`splitBaseSection_mul_right`).
- `splitBaseWeight θ hΦ z z₁ a = (Π_w sphericalSectionWeight q_w z_w (labelledExponent a ℓ_w ·)) ·
  sphericalSectionWeight p z₁ a.1`, with `q_w` the residue cardinality of `K_w` and the residue
  cardinality of `ℚ_p` in the last factor.
- `splitBaseSection_out`: assume that `p` is unramified in `K` (hypothesis
  `IsUnramifiedAt (rationalPrimePlace p) K`). For Iwasawa exponents `I` of the level and every
  coset `q`,
  `splitBaseSection r z z₁ (baseCoordinates q.out) = splitBaseWeight θ hΦ z z₁ (I.exponent q)`.
  The representative is `t u k` with `k` in the level. The section is right invariant, the
  coordinates of `t u` are upper triangular as above, `K_w` and `ℚ_p` have ramification index one
  (`splitPlaceField_ramificationIndex`, which uses that `p` is unramified in `K`, and
  `rational_canonical_ramificationIndex`), so `ord(p^k) = k` in each factor, and the value
  is given by `sphericalPrincipalSeriesSection_of_isUpperTriangular`.
- `baseProductHaar_isHaarMeasure`: the product measure is a Haar measure.
- `integral_complexHeckeFunction_splitBaseSection`: assume that `p` is unramified in `K` and
  that the level is open. For every element `f` of the rational Hecke algebra of the level,

  `∫ f(ψ⁻¹ x) · splitBaseSection r z z₁ x d(baseProductHaar) =
  Σ_q f(q) · splitBaseWeight θ hΦ z z₁ (I.exponent q)`,

  where `ψ = baseCoordinates`. The integral is carried to `G(ℚ_p)` with the transported Haar
  measure, which gives the level volume one (`map_baseCoordinates_symm_level`). There it is a
  finite sum over the cosets (`integral_cosetFunction_mul`), evaluated by
  `splitBaseSection_out`.
- `integral_fj_splitBaseSection`: for a spherical base change datum `B` of a test datum `D`,

  `∫ f_j(ψ⁻¹ x) · splitBaseSection r z z₁ x d(baseProductHaar) =
  Σ_q φ_j(q) · splitBaseWeight θ hΦ z z₁ (N(I'.exponent q))`,

  where `I' = B.extensionIwasawa` and `N = normCochar (r+1) (frobeniusCMPerm hΦ θ) (f j)` with
  `f = localDegree p θ nfun`. It combines the previous item for `B.baseIwasawa` with
  `SphericalBaseChange.sum_hom_weight`. The two hypotheses of the previous item come from the
  test datum: `D.cmUnramified` (`p` is unramified in `K`) and `D.baseOpen` (the level is open).

## Sources

The normalized spherical sections, their values on the Borel subgroup and the Satake characters
as integrals against them are those of the module `SatakePrincipalSeriesSection`, following
Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
nulle*, Mém. SMF 124 (2011), Chapter I, §I.3. The spherical base change datum and its
normalized Satake transform are those of the module `KottwitzSphericalBaseChange`, after
Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §5. The computations of this module follow no specific published proof. They
are derived from the coordinates and measure normalizations of the modules named above.
