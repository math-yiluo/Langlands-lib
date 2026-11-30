# The positive-rank full-source truncation estimate with the coroot Haar weight

`FullSourceTruncationEstimateStatement` (module
`Langlands.Global.AdelicFullSourceTruncationEstimate`) is a derived
positive-rank full-source estimate, compare Delorme, *On the spectral theorem
of Langlands*, Advances in Mathematics 426 (2023), 109107, Theorem 7.1,
pp. 25–26, for `P = G`. It holds for every family of weights `vol` whose
full-group value is `c⁻¹`, where `c > 0` is a scalar whose existence the
statement asserts. This module proves the same conclusion for every family
`vol` satisfying `IsTruncationHaarWeight` (module
`Langlands.Global.AdelicTruncationHaarWeight`), whose full-group value is the
inverse of the transport scalar of the norm-one quotients. The main theorem is
`fullSourceTruncationEstimate_of_haarWeight`. The weights correspond to
Delorme's `C_Q`, defined at the beginning of §7 (p. 22) and entering through
(7.8) (p. 24) and (7.9)–(7.12) (p. 25).

Delorme fixes a good maximal compact subgroup of `G(𝔸)` in good position
with respect to the minimal Levi subgroup (§2, p. 5); his proof of Theorem 7.1
uses the partition (7.6) (p. 24), taken from Arthur, *A trace formula for
reductive groups I*, Duke Math. J. 45 (1978), Lemma 6.4, pp. 941–942, under
the hypotheses on the compact in Arthur's §1 (p. 917). The hypotheses on `K`
here (a maximal compact subgroup with minimal Iwasawa coverage, together with
the covering conditions on `C`) do not imply good position. For `SL₂` over `ℚ`,
the compact `u SO(2) u⁻¹ × ∏_p SL₂(ℤ_p)`, with `u` upper unipotent, satisfies
them, but the Lie algebra of `u SO(2) u⁻¹` is not orthogonal to that of the
diagonal torus, as Arthur's condition (iii) requires. The theorem of this
module holds for every `K` satisfying its hypotheses. Its proof uses Library
theorems proved under these hypotheses, in particular the simple-root decay of
the inducing form and the exhaustion of the norm-one quotient by
characteristic regions, and does not assume good position.

## Fixed data

- `F` is a number field, `G` an affine group scheme over `Spec F`, locally of
  finite type, with affine structure morphism, and `fam` a standard parabolic
  family of `G` (it contains the connected reductivity of `G`, the maximal
  split torus `fam.T`, the generic cocharacter `fam.ν`, the relative coroots,
  and the minimal and full standard parabolics `fam.bot`, `fam.top`).
- `M_G = fam.M fam.top` is the Levi subgroup of the full parabolic; `dm` and
  `dg` are the Haar measures `normOneRationalQuotientHaarMeasure` of the
  norm-one rational quotients of `M_G` and of `G`.

## Definitions

- `fam.IsTopPairingTransportScalar hK t`, for a subgroup `K ⊆ G(𝔸)` with
  `hK : IsCompact K` and `t : ℝ≥0`, is the transport identity of
  `TopPairingTransportStatement` (module
  `Langlands.Global.AdelicTopPairingTransport`) with the scalar `t`. Let
  `f`, `g` be smooth rationally invariant functions
  (`FinitePlotSmoothRationalFunctions F G`), let `x` be a point of the full
  parabolic with image `a ∈ G(𝔸)`, and let `s ∈ ℂ`. Assume
  `f(a y) = f(y)` and `g(a y) = s g(y)` for all `y`, and that
  `b(q) = f(q̇) · conj g(q̇)` is integrable on the norm-one rational quotient
  of `G` for `dg`. Then the compact-times-Levi integrand
  `fam.squareIntegrablePairingIntegrand K fam.top x f g` is integrable for
  the product of the probability Haar measure of `K` and `dm`, and its
  integral is `conj(s) · t · ∫ b dg`.
- `fam.TopSourceWeakPairingExpansionAt hK c`, for `hK` the Iwasawa coverage
  `P₀(𝔸) K = G(𝔸)` of the minimal parabolic and `c : ℝ`, is the conclusion of
  `TopSourceWeakPairingExpansionStatement` (module
  `Langlands.Global.AdelicTopSourceWeakPairingExpansion`) for the scalar `c`.
  For every matrix representation `rho`, smooth structure `hsmooth`,
  differential commutator `hcalc`, square-integrable inducing form `φ` along
  the full parabolic, logarithmically square-integrable automorphic form `Φ`
  with integrable unshifted norm-one pairing `fam.truncatedPairingIntegrand 1 φ Φ`,
  and every parameter `λ`: if the twist `E` of `φ` by `λ` is its own weak
  constant term along the full parabolic, the weak constant terms of `E`
  along the proper standard parabolics are zero, and `Φ` has a weak constant
  term along every proper standard parabolic, then there are expansion data
  for `E` and `Φ` at the unit central translate with exponent set `{0}` at
  the full parabolic and zero data at the proper parabolics. Moreover, for
  every `vol` with `vol fam.top = c⁻¹` and every `T`, their regularized
  pairing is the norm-one integral `∫ fam.truncatedPairingIntegrand 1 φ Φ dg`.
- `fam.TopSourceTruncationEstimateAtStatement hK C T₀ vol` and
  `fam.FullSourceTruncationEstimateAtStatement hK C T₀ vol` are the
  conclusions of `TopSourceTruncationEstimateStatement` and
  `FullSourceTruncationEstimateStatement` after their choice of `c` and
  their condition `vol fam.top = c⁻¹`, copied word for word, for the given
  `vol`. The second has the following premises: a matrix embedding `rho`
  with `IsClosedSubgroup rho`, smooth data `hsmooth`, `hcalc`, a
  logarithmically square-integrable automorphic form `Φ` for `K`, a
  square-integrable inducing form `φ` for `K` along the full parabolic, the
  Iwasawa coverage `hKP` of `K` for the full parabolic, a root presentation
  `r` of the full parabolic such that the underlying scheme morphisms of its
  torus embedding `r.data.i : r.data.T ⟶ G` and of its split-component factor
  `r.data.f : fam.A fam.top ⟶ r.data.T` are monomorphisms and the relative
  Weyl group of `r.data.i` is finite, split-torus conditions `hA`, `hT` for
  `fam.A fam.top` and `r.data.T`, a function `E` of the complex parameter agreeing with
  `hKP.eisensteinSeries φ λ` at every `r`-regular parameter above some
  threshold, and linear coordinates `e`, `ec`, `eT`, `eZ` with
  `ec (imaginarySlice x) = imaginaryParameter (e x)`. Its conclusion is the
  list of `FullSourceTruncationEstimateStatement`: `R > 0`, labels `L`,
  expansions, functions `omega` and domains `DOmega`, with the generic set
  `U` equal to the whole space, the weak-constant-term expansion relation
  and labelling on `U` at every central translate `z`, openness of
  `DOmega T z`, its containing the imaginary slice, complex
  differentiability of `omega T z` on it and its agreement with
  `fam.regularizedPairing vol (expansion x z) T` on `U` for `R`-regular `T`.
  Finally, for every `δ > 0` and bounded set `Λ` there are `B > 0`, `ε > 0`
  and `k` such that for `R`-regular `T` with `α(T) ≥ δ ‖eT T‖` for all simple
  roots, every `z` and `x ∈ Λ`, the pairing integrand of `E (ec (i x))` and
  `Φ` at `z` is integrable on the characteristic region of `T`, and the
  characteristic pairing differs from `omega T z (i x)` by at most
  `B e^{−ε ‖eT T‖} (1 + ‖eZ (H_G(z))‖^k)`. The first statement has in
  addition the premises (a)–(d) of `TopSourceTruncationEstimateStatement`:
  integrability of `fam.truncatedPairingIntegrand 1 φ Φ` for `dg`, vanishing
  of the weak constant terms of `φ` along the proper standard parabolics,
  existence of weak constant terms of `Φ` along them, and the exponential
  bound for comparable increments of `fam.truncatedPairing hK C T₀ T 1 φ Φ`
  on each sector. In both statements the integrand at a class `y` evaluates
  the functions at the chosen norm-one representative `Quotient.out y`
  translated by the central point of `z`.

## Theorems

1. `exists_topPairingTransportScalar_mass`: for every subgroup `K` with
   `IsCompact K` there is `t > 0` with
   `(dm univ).toReal = t · (dg univ).toReal` and
   `fam.IsTopPairingTransportScalar hK t`.
2. `topSourceWeakPairingExpansionAt_of_scalar`: for `hK` the Iwasawa
   coverage of `K` for the minimal parabolic and
   `c : ℝ≥0` with `0 < c` and `fam.IsTopPairingTransportScalar hK.isCompact c`,
   `fam.TopSourceWeakPairingExpansionAt hK c` holds.
3. `topSourceTruncationEstimateAt_of_expansion`: let `C` be compact factor
   data for the unipotent radical and Levi subgroup of `P₀` and `T₀ ∈ V fam.T`.
   Assume that `fam` has a simple relative root, `K` is a maximal compact
   subgroup, `C.compactSubgroup = K`, `C` satisfies the rational covering
   `ArthurTruncation.IsRationalCovering` (Delorme (7.1), p. 22), and every
   point of the norm-one quotient lies in the characteristic region
   `fam.truncationRegion hK C T₀ T` of some `T`. If
   `fam.TopSourceWeakPairingExpansionAt hK c` and `vol fam.top = c⁻¹`, then
   `fam.TopSourceTruncationEstimateAtStatement hK C T₀ vol`.
4. `fullSourceTruncationEstimateAt_of_expansion`: under the same premises,
   `fam.FullSourceTruncationEstimateAtStatement hK C T₀ vol`.
5. `fullSourceTruncationEstimate_of_haarWeight`: under the five premises of 3
   on `fam`, `K`, `C`, `T₀`, for every `vol` with
   `fam.IsTruncationHaarWeight hK vol`,
   `fam.FullSourceTruncationEstimateAtStatement hK C T₀ vol`.

## Proofs

1. The proof is that of `topPairingTransport`. The full Levi embedding
   `M_G → G` is an isomorphism; `normOneQuotientIsoHaar` gives `t > 0` such
   that the induced map of norm-one quotients carries `dm` to `t · dg`. After
   right translation by `k ∈ K`, which preserves `dg`, and the skew product
   over the probability measure of `K`, the map
   `(k, m) ↦ class of m k` carries the product measure to `t · dg`. The
   integrand at `(k, m)` is `conj(s) · b(class of m k)`, which gives the
   identity. Evaluating the measure identity at the whole quotient gives
   `dm univ = t · dg univ`.
2. The proof is that of `topSourceWeakPairingExpansion`, with the given
   scalar in place of the one obtained there from `topPairingTransport`.
   The expansion at the full parabolic is the constant polynomial
   `c · ∫ fam.truncatedPairingIntegrand 1 φ Φ dg` with exponent `0`; the
   transport identity at `s = 1` gives the expansion relation, and the
   weight `c⁻¹` cancels the constant in the regularized pairing.
3. The proof is that of `topSourceTruncationEstimate`, with the given weak
   pairing expansion in place of `topSourceWeakPairingExpansion`.
4. The proof is that of `fullSourceTruncationEstimate`, with 3 in place of
   `topSourceTruncationEstimate`. It discharges the premises (a)–(d) of 3 by
   the same Library theorems as there, among them
   `squareIntegrableInducedFormAmbientDecay`,
   `topSquareIntegrableNormOneDecayReduction` and
   `topCharacteristicPairingIntegrability` for (a);
   `squareIntegrableInducedFormRelativeWeakTermVanishing` and
   `properWeakTermVanishing` for (b);
   `logSquareIntegrableWeakConstantTermExistence_of_automorphy` for (c);
   `squareIntegrableInducedFormSiegelGrowth`, `relativeMaximalRemainderDecay`,
   `exists_siegelRootDecay_of_weakTermVanishing`,
   `hasSiegelChamberGrowth_of_logSquareIntegrable` and
   `characteristicPairingRootDecay` for (d). The universal premises of
   these theorems come from `adelicNormalizedExponentDecompositionReduction`
   with `parabolicHarishChandraFiniteness`, and from
   `constantTermAutomorphy`. Positivity of the dimension `N` of the matrix
   embedding follows from the simple root by
   `standardIndex_eq_top_of_rank_zero`.
5. Theorem 1 for the compact `K` gives `t` with the mass identity and the
   transport identity. `top_eq_inv_of_isTruncationHaarWeight` (module
   `Langlands.Global.AdelicTruncationHaarWeight`) gives `vol fam.top = t⁻¹`.
   Theorem 2 gives the weak pairing expansion for `t`, and theorem 4 gives the
   estimate.

## Relation to the source

Delorme's weights are `C_Q = vol(𝔞_Q^G / L_Q)` for Lebesgue measures fixed in
(2.2) (p. 7). For `Q = G` the quotient `𝔞_G^G / L_G` is a point and `C_G = 1`,
the Haar measures of `G(𝔸)¹`, `K` and `M_G(𝔸)¹` being normalized compatibly.
The Library fixes these Haar measures independently. The coroot Haar weight at
`G` is the resulting comparison constant `t⁻¹`, with `t` the mass ratio of
theorem 1, and this is the weight used in theorem 5. So theorem 5 is a derived
positive-rank full-source estimate with the weights of `IsTruncationHaarWeight`
at every standard parabolic, for the compacts described above. Delorme proves
Theorem 7.1 by induction on `dim 𝔞₀^G` for a compact in good position; the
module treats `P = G` in positive rank and does not cover the rank-zero case
or proper `P`.
