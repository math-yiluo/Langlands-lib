# The relative truncation is a projection on the Levi quotient

Module `Langlands.Global.AdelicRelativeTruncationProjectionPairingStatement`, namespace
`Langlands.Global`. It states one proposition, `RelativeTruncationProjectionPairingStatement`,
and proves nothing. Imports:

- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, which
  brings in the relative truncation `ArthurTruncation.relativeTruncation` and the four
  conditions on the compact subgroup `K` (they are the conditions on `K` in
  `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`), together with the norm-one
  quotients `AdelicGroupPoints.NormOneRationalQuotient` and the quotient measures
  `LeftCosetSpace.discreteQuotientMeasure`;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` and, through its import
  `Langlands.Global.AdelicLeadingCuspidalComponents`, the automorphic forms
  `StandardParabolicFamily.IsAutomorphicOn`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, for `StandardParabolicFamily.finsetIndex`;
- `Langlands.Global.AdelicGroupNormOneFunctorial`, for the map `AdelicGroupPoints.map` of
  adelic points along the Levi embedding `M_Q → G`.

## Sources

- J. Arthur, *An introduction to the trace formula*, in *Harmonic analysis, the trace formula,
  and Shimura varieties*, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12):
  - Proposition 13.1, printed p.68: (a) the constant term of `Λ^T φ_1` along `P_1` vanishes at
    `x_1` unless `ϖ(H_{P_1}(x_1) − T) ≤ 0` for every `ϖ ∈ Δ̂_{P_1}`; (b) `Λ^T ∘ Λ^T = Λ^T`;
    (c) `(Λ^T φ_1, φ_2) = (φ_1, Λ^T φ_2)` for `φ_1 ∈ B_loc(G(ℚ) \ G(𝔸)^1)` and
    `φ_2 ∈ C_c(G(ℚ) \ G(𝔸)^1)`. On p.69, the proof of (b) evaluates `Λ^T(Λ^T φ)` and shows
    that every term with `P_1 ≠ G` vanishes by (a). The proof of (c) unfolds the sum over
    `P(ℚ) \ G(ℚ)` and moves the integral over `N_P(ℚ) \ N_P(𝔸)` from `φ_1` to `φ_2`. The remark
    after it (p.69) says that `Λ^T` extends to an orthogonal projection of
    `L²(G(ℚ) \ G(𝔸)^1)`. Arthur defines `Λ^T` for "suitably regular" `T ∈ 𝔞_0^+` (p.68);
  - Proposition 13.2(a), printed p.71: if `φ` is uniformly tempered, `Λ^T φ` is rapidly
    decreasing, with the height and the definition of rapid decrease on Siegel sets on p.70;
  - p.73: the relative truncation `Λ^{T,P_1}`, which takes functions on `P_1(ℚ) \ G(𝔸)^1` to
    functions on `M_{P_1}(ℚ) N_{P_1}(𝔸) \ G(𝔸)^1`, a sum over `P_0 ⊆ Q ⊆ P_1` and
    `δ ∈ Q(ℚ) \ P_1(ℚ)` with the sign `(−1)^{dim(A_Q/A_{P_1})}`, the sign of
    `ArthurTruncation.relativeTruncation`;
  - p.24: the choice of a suitable maximal compact subgroup `K`.
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85):
  - Lemma 1.3, stated on pp.91–92 and proved on p.92: for continuous functions `φ_1`, `φ_2` on
    `G(ℚ) \ G(𝔸)^1` with `φ_1` slowly increasing and `φ_2` rapidly decreasing,
    `(Λ^T φ_1, φ_2) = (φ_1, Λ^T φ_2)`. The proof notes that the inner product is an absolutely
    convergent integral. In three equalities it unfolds the sum over `P(ℚ) \ G(ℚ)` into
    integrals over `N(ℚ) \ N(𝔸)` and `P(ℚ) \ G(𝔸)^1`, then moves the variable `n` of the
    constant term from `φ_1` to `φ_2`. The remark after the proof (p.92) says that
    `Λ^T` extends to an orthogonal projection on `L²(G(ℚ) \ G(𝔸)^1)`;
  - Lemma 1.4, stated on pp.95–96 and proved on pp.96–97: the estimate of rapid decrease of
    `Λ^T φ` on Siegel sets, the source of Proposition 13.2.
- J. Arthur, *A trace formula for reductive groups I: terms associated to classes in `G(ℚ)`*,
  Duke Math. J. 45 (1978), 911–952, registered as
  `arthur-1978-trace-formula-reductive-groups-I` (PDF page = printed page − 910):
  - §5, Lemma 5.1, printed p.936: for `x ∈ G(𝔸)^1` and `X ∈ 𝔞_P`,
    `∑_{δ ∈ P(ℚ) \ G(ℚ)} τ̂_P(H(δx) − X) ≤ c (‖x‖ e^{‖X‖})^N`;
  - §5, Corollary 5.2, printed p.937: for `T ∈ 𝔞_0` and `N ≥ 0` there are `c'`, `N'` such that
    for every function `φ` on `P(ℚ) \ G(𝔸)^1` and all `x, y ∈ G(𝔸)^1`,
    `∑_{δ ∈ P(ℚ) \ G(ℚ)} |φ(δx)| τ̂_P(H(δx) − H(y) − T)
    ≤ c' ‖x‖^{N'} ‖y‖^{N'} sup_{u ∈ G(𝔸)^1} |φ(u)| ‖u‖^{−N}`;
  - §6, printed p.941: the Siegel sets `S^{P_1}(T_0, ω)` (`ω` a compact subset of
    `N_0(𝔸) M_0(𝔸)^1`, the condition `α(H_0(a) − T_0) > 0` for `α ∈ Δ_0^{P_1}`) and the choice
    of `ω`, `T_0` with `G(𝔸) = P_1(ℚ) S^{P_1}(T_0, ω)`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  in *On certain L-functions*, Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
  - §2, printed p.312: the truncation `Λ^T` and the relative truncation `Λ^{T,P}`. Lapid prints
    the sign `(−1)^{dim 𝔞_Q^G}` in the relative truncation, which differs from Arthur's
    `(−1)^{dim 𝔞_Q^P}` by the factor `(−1)^{dim 𝔞_P^G}`, independent of `Q`;
  - §5.2, printed p.320: in the comparison of regularized and ordinary inner products, the
    identity `∫_{P \ G(𝔸)^1} Λ^{T,P} φ(g) conj(ψ(g)) τ_P(H_P(g) − T) dg
    = ∫_{P \ G(𝔸)^1} Λ^{T,P} φ(g) conj(Λ^{T,P} ψ_P(g)) τ_P(H_P(g) − T) dg`;
  - printed p.321: the proof of Lemma 5(1) "using (8), (9) and the fact that `Λ^T` is a
    projection", and formula (11), the polynomial exponential dependence on `T` of
    `∫_{G \ G(𝔸)^1} Λ^T φ(g) conj(Λ^T ψ(g)) dg`, for which Lapid refers to Lapid–Rogawski 2003,
    Proposition 8.4.1.

Provenance: derived. Arthur's projection property concerns `Λ^T` on `G(ℚ) \ G(𝔸)^1`. The
statement applies it to the Levi subgroup `M_Q` of a standard parabolic subgroup `Q` and writes
it on `G(𝔸)` with the relative truncation `Λ^{T,Q}` (Arthur 2005, p.73; Lapid 2011, p.312), for
automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` restricted to the translates `M_Q(𝔸)^1 g`, in the
form of the identity `(Λ^T φ, Λ^T ψ) = (Λ^T φ, ψ)`, which does not need `ψ` to be square
integrable. Applied to constant terms and integrated over `g`, it gives the identity of Lapid
2011, p.320, quoted above, whenever the integrals over `g` converge.

## The statement

`RelativeTruncationProjectionPairingStatement` quantifies over: a number field `F`; a connected
reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic cocharacter `ν` (`hν`);
reflection data `D`; the bijectivity `hρ` of the restriction of characters of the minimal
standard parabolic subgroup to the torus; a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (maximal compact; Iwasawa for the
minimal standard parabolic subgroup, `hK₀`; Iwasawa for every standard parabolic subgroup;
compatible with the positive torus of every Siegel setup); a closed matrix embedding
`rho : G → GL_N`; and a smooth structure `hsmooth` of relative dimension `d`. Write
`𝓕 = ofMaximalSplitTorus hG i hi ν hν` and `K_∞ = K ∩ G(F_∞)` (`K.comap (ofInfinite F G)`).

The conclusion: there is a real `c₀` such that for

- every `SQ ⊆ simpleFinset ν hG hi` (the standard parabolic subgroup `Q = 𝓕.finsetIndex SQ`,
  with `Δ_0^Q = SQ`, and its Levi subgroup `M_Q = 𝓕.M Q`),
- every Haar measure `μ_M` on `M_Q(𝔸)^1 = normOneSubgroup F M_Q`, with quotient measure
  `μMQ = LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F M_Q) … μ_M` on
  `M_Q(F) \ M_Q(𝔸)^1 = NormOneRationalQuotient F M_Q`,
- all `φ, ψ : G(𝔸) → ℂ` with `𝓕.IsAutomorphicOn hsmooth K_∞ rho Q` (automorphic forms on
  `Q(F) U_Q(𝔸) \ G(𝔸)`),
- every `g ∈ G(𝔸)`, and every `T ∈ V T` with `c₀ < α(T)` for every
  `α ∈ simpleRelativeRoots i ν`,

writing `x(q) = m g` for the image `m` in `G(𝔸)` of the representative `q.out ∈ M_Q(𝔸)^1` of
`q` under the Levi embedding `𝓕.l Q ≫ 𝓕.p Q` (`AdelicGroupPoints.map`) and
`Λ^{T,Q} = relativeTruncation hG hi D hK₀ hρ SQ T`:

1. `q ↦ Λ^{T,Q} φ(x(q)) · conj(Λ^{T,Q} ψ(x(q)))` is integrable for `μMQ`;
2. `q ↦ Λ^{T,Q} φ(x(q)) · conj(ψ(x(q)))` is integrable for `μMQ`;
3. `∫ Λ^{T,Q} φ(x(q)) · conj(Λ^{T,Q} ψ(x(q))) dμMQ(q) = ∫ Λ^{T,Q} φ(x(q)) · conj(ψ(x(q))) dμMQ(q)`.

The threshold `c₀` depends only on the data before it, not on `Q`, `μ_M`, the forms, `g` or
`T`. The integrands do not depend on the choice of representatives `q.out`: `ψ` and
`Λ^{T,Q} φ` are left invariant under `M_Q(F) ⊆ Q(F)`, the latter by step 1 below.

## Correspondence with the sources

- *The form of the projection property.* For an orthogonal projection `Λ` of a Hilbert space
  and `φ`, `ψ` in it, `(Λφ, Λψ) = (Λ(Λφ), ψ) = (Λφ, ψ)`. The statement is this identity for the
  truncation on `M_Q(F) \ M_Q(𝔸)^1`, applied to the functions `m ↦ φ(m g)` and `m ↦ ψ(m g)`.
  These functions are of moderate growth but in general not square integrable (for instance,
  when `ψ` is an Eisenstein series), so the `L²` projection of Arthur's remarks (2005, p.69;
  1980, p.92) does not apply to them directly. The left-hand side only involves the truncations,
  which are rapidly decreasing; the right-hand side converges because `Λ^{T,Q} φ` is rapidly
  decreasing and `ψ` is of moderate growth. The identity says that `Λ^{T,Q} φ` is orthogonal to
  `ψ − Λ^{T,Q} ψ`; this is the form in which Lapid uses "the fact that `Λ^T` is a projection"
  (p.321), and in which it enters the identity on p.320.
- *The role of `g`.* The forms are functions on `Q(F) U_Q(𝔸) \ G(𝔸)`, and
  `M_Q(F) \ M_Q(𝔸)^1` embedded by `m ↦ m g` is one slice of this space; the statement concerns
  every slice. These slices are what one integrates: by the Iwasawa decomposition
  `G(𝔸) = U_Q(𝔸) M_Q(𝔸)^1 A_Q(ℝ)^0 K`, an integral over `Q(F) \ G(𝔸)^1` of a left
  `U_Q(𝔸)`-invariant function is an integral over the slices at `g = a k`
  (`a ∈ A_Q(ℝ)^0 ∩ G(𝔸)^1`, `k ∈ K`) against a measure in `a` and `k`; Lapid writes the
  integrals of relatively truncated forms in this way (2011, p.318). Applied to the constant
  terms `φ_Q`, `ψ_Q` of automorphic forms on `G(F) \ G(𝔸)` (Lapid 2011, p.312:
  `Λ^{T,Q} φ = Λ^{T,Q} φ_Q`) and integrated against `τ_Q(H_Q(g) − T)`, item 3 gives the
  identity of Lapid 2011, p.320, quoted above, whenever these integrals over `g` converge (as
  for the square-integrable forms that Lapid considers there). The slices at an arbitrary
  `g = u m₁ a k` reduce to those at `a k` (step 3 below), but the statement is made for every
  `g` so that it applies to the integrands as they occur.
- *The sign.* The identity of item 3 compares one relative truncation with two, so it depends
  on the sign convention. If `Λ^{T,Q}` were replaced by `ε Λ^{T,Q}` with `ε = ±1`, the
  left-hand side would be unchanged and the right-hand side would be multiplied by `ε`. The
  statement uses Arthur's sign `(−1)^{dim 𝔞_R^Q}` (Arthur 2005, p.73), for which the term
  `R = Q` has the sign `+1` and `Λ^{T,Q}` restricts on each slice to Arthur's truncation for
  `M_Q` (step 3 below). With the sign printed by Lapid on p.312, the identity on p.320 would
  acquire the factor `(−1)^{dim 𝔞_P^G}`. Products of two relative truncations, such as the
  integrands of `I_P` on p.320, are the same for both conventions.
- *The rapid decrease behind the integrals.* The integrals converge because `Λ^{T,Q} φ` decays
  rapidly on the Levi quotient. The companion statement `RelativeTruncationRapidDecayStatement`
  (module `Langlands.Global.AdelicRelativeTruncationRapidDecayStatement`) writes this decay on
  `G(𝔸)`. For `x` in a Siegel set `S^Q(T_1, ω)` it gives
  `‖Λ^{T,Q} φ(x)‖ ≤ B ‖x‖^r exp(−n ∑_{β ∈ Δ_0^Q} β(H_0(x)))`, where `r` is chosen before `n`
  and `B` may depend on `n`. Write `x = u m a k` and split `a = a^Q a_Q`, with
  `H_0(a^Q) ∈ 𝔞_0^Q` and `a_Q` in the split component `A_Q(ℝ)^0` of the centre of `M_Q`.
  - *The exponential factor.* The simple roots `β ∈ Δ_0^Q` of `M_Q` vanish on `𝔞_Q`, so the
    exponent sees only `a^Q`. The Siegel condition gives `β(H_0(a^Q)) > β(T_1)` for every
    `β ∈ Δ_0^Q`. On this translated chamber, `exp ∑_{β ∈ Δ_0^Q} β(H_0(a^Q))` and the height of
    the Levi component `y` of `x` (in `M_Q(𝔸)^1`) bound each other up to constants and powers.
    A bound by `exp(−n ∑_β β(H_0(x)))` for every `n` is therefore Arthur's bound by `‖y‖^{−N}`
    for every `N`: rapid decrease on `M_Q(𝔸)^1` (Arthur 2005, p.70, for `M_Q`). This is the
    form of the decay that steps 4 and 5 below use.
  - *The factor `‖x‖^r`.* The exponential does not control `a_Q` or the compact factors. In
    the direction of `a_Q`, `φ` behaves like a polynomial exponential function of `H_Q(a_Q)`,
    and the fixed power `‖x‖^r` absorbs this growth.
  - *Why `r` comes before `n`.* On the Siegel set, `exp ∑_β β(H_0(x)) ≤ c ‖x‖^M` for some
    constants `c`, `M`. If `r` could grow with `n`, the choice `r = r_0 + nM` would make the
    bound follow from a polynomial bound `B ‖x‖^{r_0}` alone, with no decay at all. With `r`
    fixed, on one slice (`a_Q` and `k` fixed) `‖x‖^r` is at most a constant times a fixed power
    of `‖y‖`, which the exponential factor beats once `n` is large. So on a slice the bound is
    again rapid decrease in the Levi variable `y`. Step 4 below obtains this rapid decrease on
    `M_Q(𝔸)^1` directly from Arthur's result for `M_Q`.
- *The parameter `T`.* The functions `τ̂_R^Q` depend only on the `𝔞_R^Q`-components, so
  `Λ^{T,Q}` depends on `T` only through its projection to `𝔞_0^Q`. Arthur's "suitably regular"
  `T` is here a translate `{α(T) > c₀ for all α ∈ Δ_0}` of the positive chamber, uniform in the
  data after `c₀`.
- *The case `Q = G`.* For `SQ = Δ_0` the Levi subgroup `M_G` is `G` and `Λ^{T,G}` is `Λ^T`;
  the statement is then Arthur's projection property for automorphic forms on
  `G(F) \ G(𝔸)^1`, up to the identification of the quotients and of the Haar measures. The
  Library states the corresponding properties of `Λ^T` for other classes of functions in
  `ArthurTruncation.TruncationSelfAdjointStatement` and `ArthurTruncation.IsTruncationIdempotent`
  (module `Langlands.Global.ArthurTruncationStatement`).

## Why it is true

The following outline explains the statement; nothing is proved here. Write `π : Q → M_Q` for
the projection with kernel `U_Q`.

1. *Invariance of `Λ^{T,Q} φ`.* The summands of `Λ^{T,Q} φ` are not separately invariant under
   `Q(F)`; the sum is. Let `R ⊆ Q`. The function `y ↦ φ_R(y) τ̂_R^Q(H_R(y) − T)` is left
   invariant under `R(F)`, because `φ_R` and `H_R` are. So the summand indexed by
   `δ ∈ R(F) \ Q(F)` is well defined. For `γ ∈ Q(F)`, right multiplication `δ ↦ δγ` permutes
   `R(F) \ Q(F)`, so `Λ^{T,Q} φ(γ x) = Λ^{T,Q} φ(x)`. The Library proves this as
   `ArthurTruncation.relativeTruncation_rationalParabolic_mul`, in the module
   `Langlands.Global.ArthurTruncationCancellationProof`. Left invariance under `U_Q(𝔸)` holds
   summand by summand. For `u ∈ U_Q(𝔸)` and `δ ∈ Q(F)`, `δ u δ^{-1}` lies in
   `U_Q(𝔸) ⊆ U_R(𝔸)`, and `φ_R` and `H_R` are left `U_R(𝔸)`-invariant.
2. *The compact subgroup of `M_Q`.* Let `K_Q = π(Q(𝔸) ∩ K)`, a compact subgroup of `M_Q(𝔸)`.
   It gives an Iwasawa decomposition `M_Q(𝔸) = (P_0 ∩ M_Q)(𝔸) K_Q`. To see this, write
   `m ∈ M_Q(𝔸)` as `m = p k` with `p ∈ P_0(𝔸)` and `k ∈ K`. Then `k = p^{-1} m` lies in
   `Q(𝔸) ∩ K`, and `m = π(p) π(k)`. For `R ⊆ Q`, the height `H_R` of `G` (for `K`) restricted to
   `M_Q(𝔸)` is the height of `M_Q` along `R ∩ M_Q` for `K_Q`. Indeed, let `m = p' π(k'')` with
   `p' ∈ (R ∩ M_Q)(𝔸)` and `k'' ∈ Q(𝔸) ∩ K`. Then `π(k'') = v k''` with `v ∈ U_Q(𝔸)`, so
   `m = (p' v) k''`. Since `U_Q ⊆ U_R` and `U_R` is normal in `R`,
   `H_R(m) = H_R(p' v) = H_R(p')`. The subgroup `K_Q` need not be maximal compact or suitable in
   Arthur's sense. The intersection `K ∩ M_Q(𝔸)` is not used here, because it can fail the
   Iwasawa decomposition. An example is `GL_3` over `ℚ`, with `K` the standard maximal compact
   subgroup conjugated at one prime `p` by `1 + p^{-1} E_{13} ∈ N_0(ℚ_p)` and
   `M_Q = GL_2 × GL_1`.
3. *Reduction to the Levi subgroup.* Write `g = u m₁ a k` with `u ∈ U_Q(𝔸)`, `m₁ ∈ M_Q(𝔸)^1`,
   `a ∈ A_Q(ℝ)^0` and `k ∈ K`; this is possible because `G(𝔸) = Q(𝔸) K`. The forms `φ`, `ψ` and,
   by step 1, `Λ^{T,Q} φ` and `Λ^{T,Q} ψ` are left `U_Q(𝔸)`-invariant, and `M_Q` normalizes
   `U_Q`. So the three integrands at `m g` agree with those at `m m₁ a k`. Right translation by
   `m₁` preserves `μMQ`. For `m ∈ M_Q(𝔸)^1`, `Λ^{T,Q} φ(m a k)` is the value at `m` of Arthur's
   truncation `Λ^{T^Q}` on `M_Q` applied to the function `φ_{a,k} : m' ↦ φ(m' a k)`. This
   truncation is taken for the minimal parabolic subgroup `P_0 ∩ M_Q`, the compact subgroup
   `K_Q` of step 2 and the projection `T^Q` of `T` to `𝔞_0^Q`. Three facts give this.
   Representatives of `R(F) \ Q(F)` can be taken in `M_Q(F)`, so that
   `R(F) \ Q(F) = (R ∩ M_Q)(F) \ M_Q(F)`. For `δ ∈ M_Q(F)`, the constant term of `φ` along `R`
   at `δ m a k` is the constant term of `φ_{a,k}` along `R ∩ M_Q` at `δ m`, because
   `U_R = U_Q (U_R ∩ M_Q)` and `φ` is left `U_Q(𝔸)`-invariant. And the `𝔞_R^Q`-component of
   `H_R(δ m a k)` is that of `H_R(δ m)`, because `a` is central in `M_Q` with `H_0(a) ∈ 𝔞_Q`.
   The sign `(−1)^{dim 𝔞_R^Q}` gives the term `R = Q` the sign `+1`, as in Arthur's `Λ^T`. The
   same holds for `ψ`. On `M_Q(𝔸)^1`, `φ_{a,k}` and `ψ_{a,k}` are automorphic forms on
   `M_Q(F) \ M_Q(𝔸)^1` with one growth exponent for all their derivatives (Arthur's uniformly
   tempered functions, 2005, p.70).
4. *Convergence.* Proposition 13.2(a) for `M_Q` and `K_Q` (Arthur 1980, Lemma 1.4) says that
   `Λ^{T^Q} φ_{a,k}` and `Λ^{T^Q} ψ_{a,k}` are rapidly decreasing on the Siegel sets of
   `M_Q(𝔸)^1` for `K_Q` (Arthur 1978, §6, for `M_Q`): multiplied by any power of the norm, they
   stay bounded there. This holds once `β(T) > c_Q` for all `β ∈ Δ_0^Q`, with a threshold `c_Q`
   depending only on `M_Q`, `K_Q` and the fixed data. Arthur proves this for his suitable `K`.
   The Library proves Arthur's restricted rapid decay, with the threshold chosen before the
   function, for every connected reductive group and every compact subgroup `K` with
   `P_0(𝔸) K = G(𝔸)`. This is `ArthurTruncation.iwasawaTruncationRapidDecay`, in the module
   `Langlands.Global.ArthurIwasawaTruncationRapidDecayProof`, and by step 2 it covers `M_Q` and
   `K_Q`. There are finitely many `Q`, so `c₀ = max_Q c_Q` is one threshold for all of them. Fix
   a Siegel set `S` of `M_Q(𝔸)^1` that maps onto `M_Q(F) \ M_Q(𝔸)^1`. It has finite measure.
   Its translates `γ S`, `γ ∈ M_Q(F)`, cover `M_Q(𝔸)^1`. So for a nonnegative measurable
   function `f` on `M_Q(𝔸)^1` that is left invariant under `M_Q(F)`, the integral of `f` over the
   quotient is at most `∫_S f dμ_M`. The form `ψ` has moderate growth on `G(𝔸)`, so
   `|ψ_{a,k}(m)|` is at most a constant times a fixed power of `‖m‖`. So the integrands of items
   1 and 2 are bounded on `S`, and hence integrable over the quotient.
5. *Unfolding the truncation of `ψ`.* Write `φ' = φ_{a,k}`, `ψ' = ψ_{a,k}` and `Λ = Λ^{T^Q}`.
   For `P_0 ⊆ R ⊆ Q` write `R_Q = R ∩ M_Q` and `U = U_R ∩ M_Q`. Write `ψ'_R` for the constant
   term of `ψ'` along `R_Q`, the average over `U(F) \ U(𝔸)` with its probability measure. By
   definition, `Λψ' = ∑_R (−1)^{dim 𝔞_R^Q} E_R` with
   `E_R(m) = ∑_{δ ∈ R_Q(F) \ M_Q(F)} ψ'_R(δm) τ̂_R^Q(H_R(δm) − T)`. The term for `R = Q` is
   `E_Q = ψ'`. The computation below is the one in Arthur's proofs of Proposition 13.1(c)
   (2005, p.69) and Lemma 1.3 (1980, p.92) with `φ_1 = ψ'` and `φ_2 = Λφ'`. It is followed in
   step 6 by Proposition 13.1(a), as in Arthur's proof of 13.1(b) on p.69. Lemma 1.3 is not
   applied as stated: it assumes continuous functions, and `Λφ'` need not be continuous. What
   the computation needs is the absolute convergence of each unfolded integral, and the
   following majorant gives it.
   - *A majorant for each `R`.* There are `c` and `N'` with
     `∑_δ |ψ'_R(δm)| τ̂_R^Q(H_R(δm) − T) ≤ c ‖m‖^{N'}` for all `m ∈ M_Q(𝔸)^1`. This is
     Corollary 5.2 of Arthur 1978 (p.937) for `M_Q` and `R_Q`, with `y = 1` and the function
     `ψ'_R` on `R_Q(F) \ M_Q(𝔸)^1`. The supremum in its bound is finite. `ψ'_R(u)` is an
     average of `ψ'(vu)` over `v` in a compact fundamental domain for `U(F) \ U(𝔸)`, so
     `|ψ'_R(u)|` is at most a constant times a fixed power of `‖u‖` for all `u`. Arthur proves
     Lemma 5.1 and Corollary 5.2 with the height `H'` of his maximal compact subgroup. The
     height `H` defined with `K_Q` differs from `H'` by a bounded function. For `u = p k` with
     `p ∈ (P_0 ∩ M_Q)(𝔸)` and `k ∈ K_Q`, we have `H(u) = H_0(p)` and `H'(u) = H_0(p) + H'(k)`.
     `H'` is continuous, so it is bounded on the compact set `K_Q`. So there is a fixed
     `X_0 ∈ 𝔞_0` such that `τ̂_R^Q(H_R(u) − T) = 1` implies `τ̂_R^Q(H'_R(u) − T + X_0) = 1`.
     Corollary 5.2 for `T − X_0` then gives the bound for `K_Q`.
   - *Absolute convergence.* By step 4, `|Λφ'(m)| ‖m‖^{N'}` is bounded on the Siegel set `S`,
     which has finite measure. The function `m ↦ ∑_δ |ψ'_R(δm)| τ̂_R^Q(H_R(δm) − T)` is left
     invariant under `M_Q(F)`, because right multiplication by `M_Q(F)` permutes the cosets. So,
     as in step 4,
     `∫ |Λφ'(m)| ∑_δ |ψ'_R(δm)| τ̂_R^Q(H_R(δm) − T) dm` over `M_Q(F) \ M_Q(𝔸)^1` is finite for
     every `R`.
   - *Unfolding.* By this absolute convergence, the finite sum over `R` can be taken out of
     `∫ Λφ'(m) conj(Λψ'(m)) dm`, and Fubini's theorem justifies two more steps in each term.
     First, since `Λφ'` is left `M_Q(F)`-invariant (step 1), the sum over `δ` unfolds to an
     integral over `R_Q(F) \ M_Q(𝔸)^1`. Second, that integral is an integral over
     `R_Q(F) U(𝔸) \ M_Q(𝔸)^1` of the average over `U(F) \ U(𝔸)`. The factor
     `conj(ψ'_R(m)) τ̂_R^Q(H_R(m) − T)` is left `U(𝔸)`-invariant, so the average falls on `Λφ'`:
     `∫ Λφ'(m) conj(E_R(m)) dm
     = ∫_{R_Q(F) U(𝔸) \ M_Q(𝔸)^1} (Λφ')_R(m) conj(ψ'_R(m)) τ̂_R^Q(H_R(m) − T) dm`.
     Up to complex conjugation, this is the term for `P = R_Q` in Arthur's computation (1980,
     p.92), with `φ_1 = ψ'` and `φ_2 = Λφ'`, after the integral over `N(ℚ) \ N(𝔸)` has been
     moved onto `φ_2`.
6. *Vanishing.* Let `R ≠ Q`. Where `τ̂_R^Q(H_R(m) − T) = 1`, `ϖ(H_R(m) − T) > 0` for every `ϖ` in
   the nonempty set `Δ̂_R^Q`. Proposition 13.1(a) for `M_Q` and `K_Q` then gives
   `(Λφ')_R(m) = 0`, so every term with `R ≠ Q` vanishes. The term for `R = Q` is
   `∫ Λφ'(m) conj(ψ'(m)) dm`. Hence `(Λφ', Λψ') = (Λφ', ψ')`, which is item 3 by step 3. The
   Library proves Proposition 13.1(a),(b), with the threshold chosen before the function, for
   every connected reductive group and every compact subgroup `K` with `P_0(𝔸) K = G(𝔸)`. This
   is `ArthurTruncation.iwasawaTruncationIdempotent`, in the module
   `Langlands.Global.ArthurTruncationIdempotenceProof`. Its predicate
   `ArthurTruncation.IsTruncationIdempotent` includes the vanishing of the constant terms of the
   truncation. By step 2 it applies to `M_Q` and `K_Q` after `c_Q` is enlarged if necessary,
   and `c₀ = max_Q c_Q` still serves all `Q`. Idempotence itself is not used. For an orthogonal
   projection, the identity `(Λφ', Λψ') = (Λφ', ψ')` follows from idempotence and
   self-adjointness, and steps 5 and 6 obtain it here directly.

## Use

In computations of inner products of truncated automorphic forms, such as Lapid's proof of
Lemma 5(1) for `G` (p.321) and the same computations on a Levi subgroup `M_Q` (for instance in
proofs of formula (11) for `M_Q`), the statement replaces the inner product of two truncated
forms by the inner product of one truncated form with an untruncated one. The latter can then
be computed by unfolding the sum that defines the remaining truncation.

## Scope

The statement concerns the canonical family `ofMaximalSplitTorus`, its standard parabolic
subgroups, and automorphic forms in the sense of `IsAutomorphicOn`. It gives no bound for the
integrals and no information for `T` outside the translated chamber. Nothing is proved here.
