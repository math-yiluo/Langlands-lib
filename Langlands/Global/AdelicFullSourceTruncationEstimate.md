# The positive-rank full-source truncation estimate

The module defines the proposition `FullSourceTruncationEstimateStatement` and
proves it as `fullSourceTruncationEstimate`. The proposition is the statement of
`TopSourceTruncationEstimateStatement` (module
`Langlands.Global.AdelicTopSourceTruncationEstimate`) with four of its premises
deleted:

- (a) integrability of the unshifted norm-one pairing
  `fam.truncatedPairingIntegrand 1 φ Φ` for the norm-one quotient Haar measure;
- (b) vanishing of the weak constant term of `φ` along every proper standard
  parabolic;
- (c) existence of a weak constant term of `Φ` along every proper standard
  parabolic;
- (d) the exponential bound for comparable increments of the characteristic
  pairing `fam.truncatedPairing hK C T₀ T 1 φ Φ` on each sector.

The theorem derives (a)–(d) from results proved in the Library. It is a
derived full-source estimate in positive relative rank. It corresponds to
Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426
(2023), 109107, Theorem 7.1, pp. 25–26, for `P = G` and a compact in good
position. The comparison is proved here for every maximal compact with minimal
Iwasawa coverage satisfying the conditions below (see *Relation to the
source*).

## Fixed data

- `F` is a number field.
- `G` is an affine group scheme over `Spec F`, locally of finite type, with
  affine structure morphism.
- `fam` is a standard parabolic family of `G`. It contains the connected
  reductivity of `G` (`fam.connectedReductive`), the maximal split torus
  `fam.T` with its embedding `fam.i` and generic cocharacter `fam.ν`, the
  relative coroots, and the minimal and full standard parabolics `fam.bot` and
  `fam.top`.
- `K ⊆ G(𝔸)` is a subgroup with Iwasawa coverage `P₀(𝔸) K = G(𝔸)` for the
  minimal standard parabolic `P₀ = fam.p fam.bot` (`hK : IsIwasawaCompact`).
- `C` is compact factor data for the unipotent radical and Levi subgroup of
  `P₀` (the standard index `∅`), and `T₀` is a vector of the real cocharacter
  space `V fam.T`. Together with `K` they define the characteristic regions
  `fam.truncationRegion hK C T₀ T ⊆ G(F)\G(𝔸)¹`, the sets `𝒞_T^G` of Delorme,
  §7, pp. 22–23.

## Premises of the statement

1. `fam` has a simple relative root (positive rank, `dim 𝔞₀^G > 0`).
2. `K` is a maximal compact subgroup (`IsMaximalCompactSubgroup`).
3. `C.compactSubgroup = K`.
4. `C` satisfies the rational covering condition
   `ArthurTruncation.IsRationalCovering` (Delorme (7.1), p. 22).
5. Every point of the norm-one rational quotient lies in the characteristic
   region of some truncation vector `T`.

## Conclusion

There is `c > 0` with the following property. Let `vol` be a family of real
numbers indexed by the standard parabolics with `vol fam.top = c⁻¹`; the other
values are arbitrary. Let `rho : G → GL_N` be a closed matrix embedding
(`IsClosedSubgroup rho`), and let `hsmooth`, `hcalc` be a smooth structure of
relative dimension `d` and the adelic differential commutator, which define
derivatives. Let `Φ` be a logarithmically square-integrable automorphic form
(`IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ`): an
automorphic form on `G(F)\G(𝔸)` for the archimedean part of `K` and `rho`,
transforming under a unitary character of the split component, with
`Φ / σ^m` square-integrable on the rational quotient for some `m`, where `σ`
is the logarithmic height defined by `rho`. Let `φ` be a square-integrable
inducing form for `K` along the full parabolic `fam.p fam.top`
(`IsSquareIntegrableInducedForm`). Let `hKP` be Iwasawa coverage of `K` for
`fam.p fam.top`, let `r` be a root presentation of the full parabolic such
that the underlying scheme morphisms of its torus embedding
`r.data.i : r.data.T ⟶ G` and of its split-component factor
`r.data.f : fam.A fam.top ⟶ r.data.T` are monomorphisms and the relative Weyl
group of `r.data.i` is finite, with `hA` and `hT` saying that the split
component `fam.A fam.top` and the torus `r.data.T` are split tori, and let `E`
be a function of the
complex parameter `λ ∈ 𝔞_{G,ℂ}^*` that agrees with the Eisenstein series
`hKP.eisensteinSeries φ λ` at every `r`-regular parameter above some
threshold. Let `e`, `ec`, `eT`, `eZ` be linear coordinates on
`𝔞_G^*`, `𝔞_{G,ℂ}^*`, `V fam.T` and the real character dual of the full
parabolic, with `ec (i x) = imaginaryParameter (e x)`.

Then there are `R`, affine exponent labels `L Q` for every standard `Q`,
expansions `expansion x z Q`, functions `omega T z` and sets `DOmega T z` such
that, with `U` the set of real coordinates `x` for which `ec (i x)` lies in
the generic region `fam.genericParameterRegion fam.top L`:

- `0 < R`, and `U` is the whole space (so it is open and dense);
- for `x ∈ U` and every point `z` of the positive split component `A_G^∞`,
  the data `expansion x z` satisfy `IsWeakConstantTermPairingExpansion` for
  `E (ec (i x))` and `Φ` at the central translate `z`, and their exponents are
  among the labels at `ec (i x)`;
- for every `T` in the relative coroot span with `α(T) ≥ R` for every simple
  root `α` (`IsRegularTruncationParameter R T`) and every `z`, `DOmega T z` is
  open and contains the imaginary slice, `omega T z` is complex
  differentiable on it, and on `U` it equals the regularized pairing
  `fam.regularizedPairing vol (expansion x z) T`;
- for every `δ > 0` and bounded set `Λ` of real coordinates there are
  `B > 0`, `ε > 0` and `k : ℕ` such that for every such regular `T` with
  `α(T) ≥ δ ‖eT T‖` for every simple root `α`, every `z` and every `x ∈ Λ`,
  the integrand of `E (ec (i x))` and `Φ` at `z` is integrable on the
  characteristic region of `T`, and the characteristic pairing differs from
  `omega T z (i x)` by at most
  `B e^{−ε ‖eT T‖} (1 + ‖eZ (H_G(z))‖^k)`.

The integrand is `fam.truncatedPairingIntegrand z E' Φ`, the function
`y ↦ E'(ẏ exp Z) · conj Φ(ẏ exp Z)` on the norm-one rational quotient, where
`ẏ` is the chosen norm-one representative `Quotient.out y` of the class `y`;
the characteristic pairing is its integral over the region for the norm-one
quotient Haar measure. For the full parabolic every parameter is regular for
`r` (its unipotent root set is empty), so the hypothesis on `E` identifies
`E λ` with the one-term height twist of `φ` for every `λ`; this twist and `Φ`
are left invariant under the rational points, so for them the convention gives
the usual descended product.

## Proof

The proof applies `topSourceTruncationEstimate` to the five premises, which
produces `c`. For the given forms it supplies the four deleted premises as
follows.

First, `0 < N`. If `N = 0`, then `standardIndex_eq_top_of_rank_zero` applied
to the closed embedding into `GL_0` shows that the minimal index `fam.bot`
equals the full index. The full index contains every simple root and the
minimal index none, so premise 1 gives a contradiction.

(a) The full-group case `J = fam.top` of
`squareIntegrableInducedFormAmbientDecay` proves
`TopSquareIntegrableChamberDecayStatement`. The reduction
`topSquareIntegrableNormOneDecayReduction` turns it into the norm-one Siegel
rapid decay `HasNormOneSiegelRapidDecay rho φ`. Then
`topCharacteristicPairingIntegrability` gives integrability of
`fam.truncatedPairingIntegrand 1 φ Φ` from this decay of `φ` and the
logarithmic square integrability of `Φ`.

(b) `squareIntegrableInducedFormRelativeWeakTermVanishing` at `J = fam.top`
gives a zero weak constant term of `φ` along every maximal standard parabolic
`removeSimpleRoot fam.top α`. The theorem `properWeakTermVanishing` extends
this to every proper standard parabolic. Its universal premise
`AdelicAutomorphicExponentDecompositionStatement` is
`adelicNormalizedExponentDecompositionReduction` applied to
`parabolicHarishChandraFiniteness`.

(c) `logSquareIntegrableWeakConstantTermExistence_of_automorphy` gives a weak
constant term of `Φ` along every standard parabolic. Its universal premises
are the same exponent decomposition and
`AdelicStandardConstantTermAutomorphyStatement`, which is
`constantTermAutomorphy` for the archimedean part of the given compact.

(d) `exists_isSiegelAlgebraicSetup` chooses an algebraic Siegel setup
`(Ts, j)` for the torus, embedding and cocharacter of the family.
`squareIntegrableInducedFormSiegelGrowth` at `J = fam.top` gives logarithmic
Siegel chamber growth (`HasSiegelChamberGrowth`) of `φ` and of its first
orbit derivatives. `relativeMaximalRemainderDecay` turns the derivative
growth into a weighted one-root bound for the remainder of `φ` after the
constant term along each maximal parabolic. With the vanishing of (b) at the
maximal parabolics, `exists_siegelRootDecay_of_weakTermVanishing` gives, for
each simple root `α`, decay of `φ` in the logarithm of `α` relative to the
square root of the Siegel modulus, with polynomial growth in a common upper
bound for the other simple-root logarithms (`HasSiegelSimpleRootDecay`).
`hasSiegelChamberGrowth_of_logSquareIntegrable`, with the derivative bounds
`logSquareIntegrableSiegelDerivativeBounds`, gives logarithmic chamber growth
of `Φ`. Both forms are continuous and left invariant under `G(F)`: `φ` by
`topInducingInvariance`, `Φ` by its automorphy. Then
`characteristicPairingRootDecay`, with the integrability of (a), gives the
comparable increment bound (d).

## Relation to the source

Delorme states Theorem 7.1 (pp. 25–26) for `φ ∈ 𝒜²_P(G)` and
`Φ ∈ 𝒜^temp(G)` and proves it by induction on `dim 𝔞₀^G` (pp. 26–33). The
module treats `P = G` in positive rank; the rank-zero case and proper `P`
are not covered here. For `P = G` the Eisenstein series is the twist of `φ`,
and the proof of the Library's `topSourceTruncationEstimate` uses the zero
exponent at the full parabolic and empty lists at the proper parabolics,
which is why `U` is the whole space. Premise (a) corresponds to the
convergence, in Delorme (3.7), p. 15, of the pairing over `[G]¹` of a
tempered form with a square-integrable form; Delorme derives it from
`𝒜²(G) ⊂ 𝒞(G)` (Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein
Series* (1995), Lemmas I.4.1 and I.4.11). Premises (b) and (c) concern the
weak constant terms of Definition 3.7 (p. 13) and their transitivity in
Lemma 3.8(iii) (p. 14). Premise (d) corresponds to the comparable increment
estimate of Lemma 7.2 (p. 26) and the shell decomposition (7.13)–(7.22),
pp. 26–28. Here it is obtained from the simple-root decay of `φ`, which
holds because the weak constant terms of `φ` along the maximal standard
parabolics vanish. The tested form here is the
logarithmically square-integrable `Φ` with unitary central character, which
is the class used in `EisensteinTemperedTruncationEstimateStatement`, rather
than an arbitrary element of `𝒜^temp(G)`.

Delorme fixes a good maximal compact subgroup `K` of `G(𝔸)` in good position
with respect to the minimal Levi subgroup (§2, p. 5). His proof of Lemma 7.2
uses the partition (7.6) (p. 24), which is Arthur, *A trace formula for
reductive groups I*, Duke Math. J. 45 (1978), Lemma 6.4, pp. 941–942, for a
compact satisfying the conditions of Arthur's §1 (p. 917). The premises on `K`
here (a maximal compact subgroup with minimal Iwasawa coverage, with the
covering conditions on `C`) do not imply good position. For `SL₂` over `ℚ`,
the compact `u SO(2) u⁻¹ × ∏_p SL₂(ℤ_p)`, with `u` upper unipotent and not the
identity, satisfies them, but the Lie algebra of `u SO(2) u⁻¹` is not orthogonal
to that of the diagonal torus, as Arthur's condition (iii) requires. The proof
here does not assume good position: the comparable increments (d) come from the
simple-root decay of `φ` through `characteristicPairingRootDecay`, and the
limit of the characteristic pairing from the exhaustion of the norm-one
quotient by characteristic regions, both proved in the Library under the
premises of this module.
