# The local two-block Jacquet integral at a real place

Module `Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanLocalJacquetRealProof`. It proves

`Langlands.Global.archimedeanTwoBlockJacquetReal : ArchimedeanTwoBlockJacquetRealStatement`,

the real statement of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md),
without changing it. Notation follows that page: `N = r + t + 2`, `P = MU` is the upper parabolic with
blocks `r + 1` and `t + 1`, `w = openCellWeyl ℝ r t`, `u'(X) = openCellUnipotent ℝ r t X`, and
`H(g)^s = heightPower ℝ r t s g`. The proof uses the modules `TwoBlockJacquetHeight`,
`ArchimedeanTwoBlockOpenCell` and `RealTwoBlockJacquet*` in `Langlands/Global/Factors`, each with its
own page.

## The data

Let `d₁`, `d₂` have ranks `r + 1`, `t + 1`, let `a ∈ ℝˣ` and `s₀ ∈ ℂ`.

1. *Principal series parameters.* `RealLeviStages.exists_expand_eq_characterList` gives parities
   `pᵢ` and exponents `zᵢ` with `expand dᵢ = characterList pᵢ zᵢ`. The standard module of `dᵢ` thus
   embeds in the principal series of these characters.
2. *The profile.* `exists_profile_jacquet_ne_zero` (module `RealTwoBlockJacquetNonvanishing`) gives a
   compact profile `φ` on `O(N)` of parity `blockCat p₁ p₂` with two properties. Its standard section
   at `Z(s₀) = twistedExponents z₁ z₂ s₀` lies in the standard module of the twisted concatenation
   `twistedList r t d₁ d₂ s₀`. And the continued Borel Jacquet functional
   `canonicalJacquetFamily (-a) hφ Z(s₀)` is nonzero at the identity. `Z(s)` is the exponent vector of
   the principal series obtained by inducing the two principal series from `P` with the twist
   `δ_P^(s/N)`.
3. *The section.* `f = twoBlockSection (-a) p₁ p₂ z₁ z₂ φ` (module `RealTwoBlockJacquetSection`). It
   is `f(g) = √δ_P(m) · Λ[κ ↦ φ(diag(κ) k)](m)` for the Iwasawa decomposition `g = b k`, where `m` is
   the Levi part of `b`. `Λ` is the Levi Whittaker coefficient built from the canonical continued
   Jacquet maps of the two blocks at the exponents `z₁`, `z₂` and the parameter `-a`.

## The induced section

The induction blocks of `twistedList` have the weights of those of `d₁ ++ d₂`
(`realInducedBlockAt_twistedList`). So the membership in step 2 gives the Fourier vanishing conditions
of `d₁ ++ d₂` for the standard section of `φ`. `isInducedSection_twoBlockSection` (module
`RealTwoBlockJacquetSlices`) then shows `IsInducedSection ℝ r t W f` for the Levi product span `W` of
`realWhittakerModel r d₁ a` and `realWhittakerModel t d₂ a`. The section is smooth, left
`U`-invariant and of finite orthogonal type. Its normalized slices are Levi coefficients of slices of
`φ`, which lie in `W` because the exact models are the ranges of the canonical maps on the standard
submodules (`realWhittakerModel_eq_range_descendingCanonical`).

## The integral

`exists_integral_eq_canonicalJacquetFamily` (module `RealTwoBlockJacquetIdentity`, applied with the
parameter `-a`) gives `σ` with the following property for `Re s > σ`. The integrand
`X ↦ jacquetIntegrand ℝ r t ψ_a f s (X)` is integrable in rectangle coordinates for the product of the
self-dual measures. Its integral is `J(s) = canonicalJacquetFamily (-a) hφ (twistedExponents z₁ z₂ s) 1`.
The proof combines several steps.

- *Chamber identity.* The modules `RealTwoBlockJacquetUnipotent` and `RealTwoBlockJacquetChamber`
  treat block exponents `ζ₁`, `ζ₂` in the strict chambers whose twisted concatenation lies in the
  chamber of `GL_N`. They are stated for an arbitrary additive parameter `b`, with
  `ψ_b x = (realScaledCharacter b).complex x`. Here they are applied with `b = -a`, because `J(s)`
  is the functional `canonicalJacquetFamily (-a)`, and `f` is built with the parameter `-a`. In the
  chamber, `J(s)` is the convergent Jacquet integral over the upper unipotent group of `GL_N`. Its
  kernel is `v ↦ F(w_N v) ψ_{-a}(v)`, where `F` is the standard section of `φ` at the shifted
  exponents `twistedExponents ζ₁ ζ₂ s = blockCat (ζ₁ + s(t+1)/N) (ζ₂ - s(r+1)/N)` and `ψ_{-a}(v)` is the standard character of `v`.
  In the exchanged block coordinates (block of size `t + 1` first), the chart
  `((u₂, u₁), X) ↦ v = [[u₂, u₂X], [0, u₁]]` of that group preserves the measures. For the long Weyl
  element `w_N`, `w_N v = diag(w_(r+1) u₁, w_(t+1) u₂) · w u'(X)` (`weylLong_mul_blockChart`), and
  this is the argument of `F` in the kernel. The standard character of `v` splits as
  `ψ_{-a}(u₂) ψ_{-a}(u₁) ψ_{-a}(X_(t,0))`, with the same parameter `-a` in all three factors, and
  `ψ_{-a}(X_(t,0)) = conj ψ_a(X_(t,0))` (`conj_realScaledCharacter`). Fubini then writes `J(s)` as
  an integral over `X`. Its integrand is the inner Levi Jacquet integral over `(u₁, u₂)`, with the
  Levi characters `ψ_{-a}(u₁) ψ_{-a}(u₂)`, times the corner phase `conj ψ_a(X_(t,0))`, which stays
  outside the inner integral. Put `m = leviOf(w u'(X))`. In the chamber the inner integral is
  `√δ_P(m)` times the Levi coefficient at the shifted exponents, evaluated at `m` on the slice of `φ`
  at `kpart(w u'(X))` (`halfModulusExp`, `leviJacquetKernel_integral` in module
  `RealTwoBlockJacquetLeviIntegral`). The constant shifts multiply the Levi coefficient by
  `|det m₁|^(s(t+1)/N) |det m₂|^(-s(r+1)/N) = δ_P(m)^(s/N) = H(w u'(X))^s`. So `√δ_P(m)` times the
  shifted Levi coefficient is `f_ζ(w u'(X)) H(w u'(X))^s` (`chamberIntegrand_eq`) for the section
  `f_ζ = twoBlockSection (-a) p₁ p₂ ζ₁ ζ₂ φ`, which is `f` when `ζᵢ = zᵢ`. The outer integrand is
  therefore `f_ζ(w u'(X)) H(w u'(X))^s conj ψ_a(X_(t,0)) = jacquetIntegrand ℝ r t ψ_a f_ζ s (X)`.
- *Continuation in the internal exponents.* The chamber identity does not apply at `z₁`, `z₂`
  themselves, since the chamber involves differences within each block. The exponents are deformed
  along `zᵢ + w Dᵢ`. Uniform growth of the section on compact sets of exponents (module
  `RealTwoBlockJacquetGrowth`) and the bounds `realMatrixHeight(w u'(X)) = 2(N + ΣX²)` for the
  matrix height `realMatrixHeight g = Σ_{i,j} (g_{ij}² + (g⁻¹)_{ij}²)`, which is distinct from the
  power `H(g)^s`, and `δ_P(leviOf(w u'(X))) ≤ (1 + ΣX²)^(-N/2)` (module `RealTwoBlockJacquetBounds`)
  give a single integrable majorant for `Re s` large. The integral is then holomorphic in `w` on a
  disc (module `RealTwoBlockJacquetContinuation`). It agrees with the entire function
  `w ↦ canonicalJacquetFamily (-a) hφ (twistedExponents (z₁ + wD₁) (z₂ + wD₂) s) 1` for large
  `Re w`. The identity theorem gives agreement at `w = 0`.

## The measure and the constant

`exists_rectMeasure_eq_smul_openCellHaar`: the matrix coordinates `rectEquiv` are a continuous linear
equivalence. The image of the product measure is an additive Haar measure on
`M_((t+1)×(r+1))(ℝ)`, hence `c · openCellHaar ℝ r t` for some `c > 0`
(`Measure.isAddLeftInvariant_eq_smul`, `Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`).
Integrability transfers, and integrals differ by the factor `c`.

The theorem takes `c(s) = c⁻¹ J(s)`. `J` is entire: `canonicalJacquetFamily` is entire in the
exponents and `twistedExponents z₁ z₂ s` is affine in `s`
(`differentiable_twistedExponents_twist`). Hence `c` is analytic everywhere, in particular meromorphic
on `ℂ` and analytic at `s₀`. And `c(s₀) ≠ 0` by step 2. For `Re s > σ` the integrand is integrable
for `openCellHaar ℝ r t`, with integral `c(s)`.

## Sources

The proof follows the archimedean argument of Shahidi, with the following division between the
sources and the formal proof.

- Shahidi, *Whittaker models for real groups*, Duke Math. J. 47 (1980), §3, pp. 120–121 (PDF pp.
  22–23). Registered as `shahidi-1980-whittaker-real`, SHA-256
  `dc8a3472b35e33290db480a7f8b9d32b42981fd19c36a79f179607979a2417af`. Relation (3.1) (p. 120)
  normalizes the Whittaker functional of a fine representation as a principal-series functional
  composed with its embedding. Proposition 3.2 (p. 120) shows that the representation induced from a
  Levi subgroup is non-degenerate. Lemma 3.1 (p. 121) uses the normalized induction in stages,
  equation (3.2), to identify the induced normalized Levi intertwining operator with the
  intertwining operator `A'` of the longest Weyl element of the Levi, first on the region of
  convergence and then by analytic continuation. Corollary 3.2 (p. 121) gives a Whittaker functional
  of the induced representation as the principal-series Whittaker functional composed with the
  induced embedding.
- Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), Proposition 3.2, p. 333 (PDF p. 38),
  and the proof of Theorem 5.1, pp. 351–352 (PDF pp. 56–57). Registered as `shahidi-1981-certain-l`,
  SHA-256 `66e7148a9c31eaf9318e7936141ae6083587fbf15e3e239af244826572483ea4`. Proposition 3.2 gives
  the entire Whittaker functional of the induced representation, for fine inducing representations.
  The proof of Theorem 5.1 (p. 352) uses three facts: the archimedean local integral converges for
  `Re s` large, there it agrees with the continued local functional (cited from relation (3.1) of
  the 1980 paper, p. 120), and a vector can be chosen whose value at the identity is nonzero.

The formal proof does not use these results as stated. The chart of the upper unipotent group and
the factorization of the full Jacquet integral through the Levi Jacquet integral (modules
`RealTwoBlockJacquetUnipotent`, `RealTwoBlockJacquetChamber` and `RealTwoBlockJacquetLeviIntegral`)
are a direct computation in `GL_N` with a measure-preserving chart and Fubini. The restriction of a
principal series to the Levi subgroup (module `RealTwoBlockJacquetRestriction`) is the normalized
induction in stages used in the proof of Lemma 3.1. The convergence for `Re s` large, the agreement
with the continued functional and the nonzero value at the identity correspond to the three facts of
the proof of Theorem 5.1, proved here for the Library's functionals. Shahidi assumes fine
representations; the proof here does not. The inducing data are standard modules embedded in
principal series (`realWhittakerModel_eq_range_descendingCanonical`), and the continued
principal-series Jacquet functionals are the Library's `canonicalJacquetFamily`, entire in all
exponents. Two parts of the formal proof are not in the sources. First, the deformation of the
internal Levi exponents, which reaches the chamber of the Borel functional. Second, the nonvanishing
argument through `RealPrincipalSeries.restrict_expand_ne_zero`, the exact evaluation
`realExactBlockStandardEvaluation` and the density `denseRange_compactFiniteEquiv`.
