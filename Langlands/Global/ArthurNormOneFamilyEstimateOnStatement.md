# Arthur's norm-one family estimate on a set of truncation parameters

**Sources.**

- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*
  (1980), `arthur-1980-trace-formula-reductive-groups-II`: the expansion of `Λ^T φ` on printed
  pp. 92–94 (PDF pp. 7–9), and Lemma 1.4 with its proof, printed pp. 95–97 (PDF pp. 10–12).
  SHA-256 `12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.
- J. Arthur, *An introduction to the trace formula* (2005), in
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`: Proposition 13.2(b), (13.5)–(13.6),
  and the outline of its proof, printed pp. 71–73 (PDF pp. 83–85).
  SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
- J. Arthur, *A trace formula for reductive groups I: terms associated to classes in `G(ℚ)`*,
  Duke Math. J. 45 (1978), `arthur-1978-trace-formula-reductive-groups-I`: Lemma 5.1 (printed
  p. 936, PDF p. 26), the definition of a suitably regular point (p. 937, PDF p. 27), Lemma 6.1
  (p. 938, PDF p. 28), Corollary 6.2 (p. 939, PDF p. 29), and the sets `𝔖^{P₁}(T₀, ω)` and
  `𝔖^{P₁}(T₀, T, ω)`, the function `F^{P₁}(x, T)` and Lemma 6.4 (p. 941, PDF p. 31), which the
  proof of Arthur 1980, Lemma 1.4, uses.
  SHA-256 `80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`.

The module `Langlands.Global.ArthurNormOneFamilyEstimateOnStatement` states a uniform version of
the fixed-level family estimate (13.5)–(13.6), in which one choice of differential operators and of
the constant serves every truncation parameter of a set `U` on which the simple roots are bounded.
It imports only `Langlands.Global.ArthurTruncationRapidDecayReduction`, where the fixed-parameter
estimate `IsNormOneFamilyEstimate` is defined. All declarations are in
`Langlands.Global.ArthurTruncation`. The module states the uniform estimate and does not prove it.
The fixed-parameter estimate is proved as `exists_isNormOneFamilyEstimate` (module
`Langlands.Global.ArthurNormOneFamilyEstimateProof`).

## The estimate on a set of parameters

`IsNormOneFamilyEstimateOn At hG hi D hK hρ ρ U c`, for a set `U ⊆ 𝔞₀ = V T` and a real number
`c`, has the hypotheses and the bound of `IsNormOneFamilyEstimate At hG hi D hK hρ ρ T`, with one
change: the truncation parameter is no longer fixed. For all

- compact factors `C` of the minimal standard parabolic with `C.compactSubgroup = K`, and a
  Siegel parameter `T₁`, which give the Siegel set `S = siegelSet hi hK hρ C Δ₀ T₁`;
- positive integers `n` and `n₀` (`N` and `N₀` in Arthur 2005, (13.5)–(13.6); `N'` and `N` in
  Arthur 1980, Lemma 1.4);
- an open compact subgroup `K₀` of `G(𝔸_{F,f})`,

there are one order `r > 0`, one finite set `ops` of differential words of order at most `r`, and
one constant `B ≥ 0`, such that for **every** `T ∈ U` with `β(T) > c` for each simple relative
root `β`, every measure space `(Ω, m)` and every family `φ : Ω → (G(𝔸_F)¹ → ℂ)` that is jointly
measurable and whose members are left invariant under the rational points of `G(𝔸_F)¹`, right
`K₀`-invariant and of class `C^r` along `G(F_∞)¹` (`IsNormOneCr At r K₀`), and every
`x ∈ S ∩ G(𝔸_F)¹`:

- `o ↦ Λ^T φ(o)(x)` is measurable, where `Λ^T` is `normOneTruncation hG hi D hK hρ T`;
- `‖x‖^n ∫_Ω |Λ^T φ(o)(x)| dm(o) ≤ B · sup_{y ∈ G(𝔸_F)¹} ‖y‖^{−n₀} ∑_{X ∈ ops} ∫_Ω |X φ(o)(y)| dm(o)`,

where `‖·‖` is the height `RepresentationGrowth.adelicSourceNorm F G ρ` and the integrals are lower
Lebesgue integrals. The choices of `r`, `ops` and `B` may depend on `U`, `c`, `C`, `T₁`, `n`, `n₀`
and `K₀`; they come before `T ∈ U`, the measure space and the family.

## The statement

`NormOneFamilyEstimateOnStatement` takes a number field `F`, an affine group scheme `G` locally of
finite type over `F` that is connected reductive (`hG`), a maximal split torus `i : T → G` (`hi`)
with a generic cocharacter `ν`, reflection data `D`, and a subgroup `K` of `G(𝔸_F)` with
`IsIwasawaCompact`: `K` is compact and `P₀(𝔸_F) K = G(𝔸_F)` for the minimal standard parabolic
subgroup `P₀`. It further takes the hypothesis `hρ` that restriction of characters,
`restrictToTorus F i ν ∅`, is a bijection from the realified rational characters `X(P₀) ⊗ ℝ` of
`P₀` onto the real character space `X(T) ⊗ ℝ` of the maximal split torus; an embedded Lie atlas
`At` on `G(F_∞)¹`; and a matrix realization `ρ : G → GL_N` with `N > 0` that is a closed immersion
(`IsClosedSubgroup ρ`). These are the hypotheses of `exists_isNormOneFamilyEstimate`. It asserts
a real threshold `c`, chosen before the set of parameters, such that
`IsNormOneFamilyEstimateOn At hG hi D hK hρ ρ U c` holds for every set `U` on which `|α(T)|` is
bounded above for each simple relative root `α`.

The simple roots appear as `simpleRelativeRoots i ν` in the threshold condition and as its finite
form `simpleFinset ν hG hi` in the boundedness condition; the two have the same elements
(`mem_simpleFinset`).

**The single parameter case.** A singleton `U = {T}` always satisfies the boundedness condition.
`IsNormOneFamilyEstimateOn.isNormOneFamilyEstimate` proves that the estimate on `U` gives
`IsNormOneFamilyEstimate` at each `T ∈ U` with `β(T) > c` for all simple roots `β`, and
`NormOneFamilyEstimateOnStatement.exists_isNormOneFamilyEstimate` proves that the statement
implies the conclusion of `exists_isNormOneFamilyEstimate`: a threshold beyond which the
fixed-parameter estimate holds.

## Mathematical provenance

Arthur 1980, Lemma 1.4, proves the estimate for one fixed, suitably regular `T`, with exponents
`N'` and `N` in the places of `n` and `n₀`. Arthur 2005, Proposition 13.2(b), states it in the form
(13.5)–(13.6), with exponents `N` and `N₀`, and outlines a proof along the same lines (printed
pp. 71–73). Neither source states the estimate with constants common to several truncation
parameters. The statement here records what the proof of Lemma 1.4 gives when `T` ranges over a
set `U`. Each choice in that proof depends on `T` only through a lower bound on the values `α(T)`,
`α ∈ Δ₀`, which is the threshold `c`, and through upper bounds on the values at `T` of finitely
many linear forms on `𝔞₀` that vanish on `𝔞_G`.

**Notation.** `P₁ ⊂ P₂` are standard parabolic subgroups, and the indices `1` and `2` follow
Arthur 1978: `𝔞₁ = 𝔞_{P₁}`; `𝔞₁²` and `𝔞₁^G` are the complements of `𝔞₂` and `𝔞_G` in `𝔞₁`;
`Δ₁` and `Δ₁²` are the simple roots of `(P₁, A₁)` and `(P₁ ∩ M₂, A₁)`; `Δ̂₁` and `Δ̂₂` are the
simple weights of `P₁` and `P₂`; and `Δ₀^1`, `Δ̂₀^1` are the simple roots and weights of
`(P₀ ∩ M₁, A₀)`, regarded as forms on `𝔞₀` that vanish on `𝔞₁`. Arthur 1978 and Arthur 1980
work over the ground field `ℚ`. Here rational points are written with `F`, as in `G(F)` and
`P₁(F)`, and archimedean points keep the sources' `ℝ`, as in `A₀(ℝ)⁰` and `n^I(ℝ)`.

**Bounded forms.** The simple roots `Δ₀` form a basis of the linear forms on `𝔞₀` that vanish on
`𝔞_G`. Each such form `λ` is therefore a fixed linear combination of simple roots, and
`|λ(T)| ≤ C_λ max_{α ∈ Δ₀} |α(T)|` with `C_λ` independent of `T`. So the hypothesis on `U` bounds
`|λ(T)|` on `U` for every such `λ`. The forms used below are of this kind: the weights in
`Δ̂₀^1`, and the roots in `Δ₁` and weights in `Δ̂₁` composed with the projection of `𝔞₀` onto
`𝔞₁`. All of them vanish on `𝔞_G ⊂ 𝔞₁`.

The dependence on `T` enters in six places.

1. **The threshold.** The proof starts from the expansion of `Λ^T φ(x)` as the sum over
   `P₁ ⊂ P₂` and `δ ∈ P₁(F) \ G(F)` of `F^{P₁}(δx, T) σ₁²(H₀(δx) − T) φ_{P₁,P₂}(δx)`
   (Arthur 1980, p. 92; Arthur 2005, p. 71), obtained by applying Lemma 6.4 of Arthur 1978
   (printed p. 941) as in the proof of Theorem 7.1 there. That lemma holds for every suitably
   regular `T` in `T₀ + 𝔞₀⁺`, where `T` is suitably regular if `α(T)` is sufficiently large for
   every `α ∈ Δ₀` (Arthur 1978, p. 937). Here `T₀ ∈ −𝔞₀⁺` and the compact subset `ω` of
   `N₀(𝔸)M₀(𝔸)¹` are reduction-theoretic data fixed once for `G`, with
   `G(𝔸) = P₁(F) 𝔖^{P₁}(T₀, ω)` for every standard `P₁`, and the reduction-theoretic lemma quoted
   there determines how large the `α(T)` must be. The required lower bound depends on `G` and
   these data, not on `T`. It may be taken nonnegative; then every `T` beyond it lies in
   `𝔞₀⁺ ⊂ T₀ + 𝔞₀⁺`, which steps 2 and 4 use. So the threshold `c` comes before `U`. In the Lean
   statement it may depend on the group data, `At` and `ρ`, but not on `U`, the Siegel set, the
   exponents or `K₀`.
2. **The representative.** Suppose that the summand of `P₁ ⊂ P₂` and `δ` is nonzero. Then
   `F^{P₁}(δx, T) = 1`, so by the definition of `F^{P₁}` (Arthur 1978, p. 941), after replacing
   `δ` by a left `P₁(F)`-translate, `δx` lies in `𝔖^{P₁}(T₀, T, ω)`. That is, `δx = p a' k` with
   `p ∈ ω`, `a' ∈ A₀(ℝ)⁰` and `k ∈ K`, where `α(H₀(a') − T₀) > 0` for `α ∈ Δ₀^1` and
   `ϖ(H₀(a') − T) ≤ 0` for `ϖ ∈ Δ̂₀^1`. Write `a' = a a₁` with `a ∈ A₁(ℝ)⁰` and
   `H₀(a₁) ∈ 𝔞₀^1`. The forms in `Δ₀^1` and `Δ̂₀^1` vanish on `𝔞₁`. So `H = H₀(a₁) − T₀^1`, with
   `T₀^1` the projection of `T₀` onto `𝔞₀^1`, satisfies `α(H) > 0` for `α ∈ Δ₀^1` and
   `ϖ(H) ≤ ϖ(T − T₀)` for `ϖ ∈ Δ̂₀^1`. The first condition puts `H` in the positive chamber of
   `𝔞₀^1`, which lies in the cone of nonnegative combinations of the coroots `α^∨`, `α ∈ Δ₀^1`.
   The coefficient of `α^∨` is `ϖ_α(H)`, with `ϖ_α ∈ Δ̂₀^1` the weight paired with `α`, so
   `0 ≤ ϖ_α(H) ≤ ϖ_α(T − T₀)`. Hence `H₀(a₁)` lies in a bounded subset of `𝔞₀^1` determined by
   `T₀` and upper bounds on the values `ϖ(T)`, `ϖ ∈ Δ̂₀^1`.

   Split `p` into its components in `N₁(𝔸) = N₂(𝔸) N₁²(𝔸)`, where `N₁² = N₁ ∩ M₂`, and in
   `M₁(𝔸)¹`. Since `a` is central in `M₁`, this gives the representative `δx = n^* n_* m a k` of
   Arthur 1980, p. 92, and Arthur 2005, p. 71. Here `n^*` and `n_*` lie in fixed compact subsets
   of `N₂(𝔸)` and `N₁²(𝔸)`. The factor `m`, the product of the `M₁`-component of `p` with `a₁`,
   lies in a compact subset of `M₁(𝔸)¹` that depends on `T` only through upper bounds on the
   `ϖ(T)`, `ϖ ∈ Δ̂₀^1`. Moreover `σ₁²(H₀(a) − T) ≠ 0`, so Lemma 6.1(i) of Arthur 1978 and
   `T ∈ 𝔞₀⁺` give `α(H₀(a)) > α(T) > 0` for `α ∈ Δ₁²`. Conjugation by `a⁻¹` therefore scales each
   root space of `N₁²` by a factor at most `1`, and `a⁻¹ n_* a` lies in a compact subset of
   `N₁²(𝔸)` independent of `T`. Arthur 2005, p. 71, writes `δx = n^* a b` with
   `b = a⁻¹ n_* a m k`, so that `φ_{P₁,P₂}(δx) = φ_{P₁,P₂}(ab)`, since `φ_{P₁,P₂}` is left
   invariant under `N₂(𝔸)`. Arthur 1980, p. 93, writes `c` for `b`.

   Both sources say that `b` lies in a compact subset of `G(𝔸)¹` that depends only on `G`. This
   holds for one fixed `T`, but the compact set containing `m` depends on `T`. Take for instance
   `P₁ = P₂ = G`. Then `N₂` and `N₁²` are trivial, `a = 1` because `δx ∈ G(𝔸)¹`, and `b = δx`.
   The representative `δx` chosen above lies in the norm-one slice `𝔖^G(T₀, T, ω) ∩ G(𝔸)¹` of
   the truncated Siegel set. The function `F^G(·, T)` itself is, on `G(𝔸)¹`, the indicator of
   the set of `G(F)`-translates of this slice; the argument uses only the chosen representatives
   in the slice. The slice grows with `T`. Suppose that `G` has positive relative rank, so that
   `Δ₀` is not empty, and let `T = t T'` with `T' ∈ 𝔞₀⁺` and `t → ∞`. Let `T^G` be the
   projection of `T` onto `𝔞₀^G` and choose `a_T ∈ A₀(ℝ)⁰` with `H₀(a_T) = T^G`. For `p ∈ ω` and
   `k ∈ K`, the point `p a_T k` lies in the slice: `α(T^G − T₀) = α(T) − α(T₀) > 0` for
   `α ∈ Δ₀`, and `ϖ(T^G − T) = 0` for `ϖ ∈ Δ̂₀`, because these forms vanish on `𝔞_G`. Since
   `ω ⊂ N₀(𝔸)M₀(𝔸)¹`, the height of this point is `H₀(p a_T k) = t T'^G`, which is unbounded in
   `t` because `α(T'^G) = α(T') > 0` for `α ∈ Δ₀`. As `H₀` is continuous, no compact set contains
   these slices for all `t`. By the bound above, however, when `T` ranges over the points of `U`
   beyond the threshold, every `b` lies in one compact subset `𝒦_U` of `G(𝔸)¹`, determined by
   `G`, `ω`, `T₀`, `K` and the bounds on `U`.
3. **Finite level, coefficients and norms.** The proof uses the compactness of the set
   containing `b` three times, and `𝒦_U` serves each time for all `T ∈ U` beyond the threshold.
   - Arthur 1980, pp. 93–95, expands `φ_{P₁,P₂}(y)` by Fourier analysis along the quotients
     `N_I⁻ \ N_I`, which are abelian and which the map `e` of (1.1) identifies with `n^I`. Write
     `Φ_y(X) = ∫_{N_I⁻(F)\N_I⁻(𝔸)} R_y(Ad(y⁻¹) Y_I^n) φ(u e(X) y) du` for the differentiated
     amplitude. The term (1.1) is then
     `(ξ^n)⁻¹ ∫_{n^I(F)\n^I(𝔸)} Φ_y(X) ψ(⟨X, ξ⟩) dX`, and the proof needs that it vanishes
     unless `ξ` lies in a lattice `L^I(K₀)` in `n^I(ℝ)` that does not depend on `y = ab`.

     The components `b_f` in `G(𝔸_f)` of the elements `b ∈ 𝒦_U` form a compact set, covered by
     finitely many cosets `g_j K₀`. So every conjugate `b_f K₀ b_f⁻¹` contains the open compact
     subgroup `K'_U = ⋂_j g_j K₀ g_j⁻¹`. Since `e` is continuous with `e(0) = 1`, there is a
     compact open additive subgroup `H_I` of `n^I(𝔸_f)` with `e(H_I) ⊂ K'_U`. Let `h ∈ H_I`.
     Since `a ∈ A₁(ℝ)⁰` and the archimedean component of `b` commute with `e(h)`,
     `y⁻¹ e(h) y = b_f⁻¹ e(h) b_f`, which lies in `K₀` because `e(h) ∈ K'_U ⊂ b_f K₀ b_f⁻¹`. The
     derivative `R(Ad(y⁻¹) Y_I^n)` is taken at the archimedean place, so it preserves right
     `K₀`-invariance. Since `N_I⁻` is normal in `N_I` with abelian quotient,
     `e(X + h) = u' e(X) e(h)` for some `u' ∈ N_I⁻(𝔸)`. The measure on `N_I⁻(F)\N_I⁻(𝔸)` is
     invariant under `u ↦ u u'`, and so `Φ_y(X + h) = Φ_y(X)`. The full integrand is not
     invariant: the change of variables `X ↦ X + h` in the integral over `n^I(F)\n^I(𝔸)`
     multiplies the Fourier coefficient by `ψ(⟨h, ξ⟩)`, so the coefficient equals `ψ(⟨h, ξ⟩)`
     times itself. Hence (1.1) vanishes unless `ψ(⟨h, ξ⟩) = 1` for all `h ∈ H_I`, that is,
     unless `ξ` lies in the rational annihilator of `H_I`, a lattice in `n^I(ℝ)`. It serves as
     `L^I(K₀)` for every `b ∈ 𝒦_U`. So does the constant `c_n(K₀)` of p. 95: for `n` large it is
     the supremum over the finitely many `I` of the sums of `|ξ^n|⁻¹` over the points `ξ` of
     these lattices whose coordinates in the basis `{Y_{α,i_α}}` are all nonzero.
   - On p. 95, `c_n(K₀) Ad(b)⁻¹ Y_I^n` is a linear combination of a finite set `{X_i}`. Its
     coefficients are continuous in the archimedean component of `b`, so they are bounded on
     `𝒦_U`. Rescaling the `X_i` by one constant makes them at most `1` in absolute value for all
     `b ∈ 𝒦_U`.
   - The comparison of `‖δx‖` with `‖a‖` (Arthur 1980, p. 96; Arthur 2005, p. 72) uses bounds
     on `‖n^*‖` and `‖b‖`. These hold uniformly on `𝒦_U` and the compact set containing `n^*`.
4. **The torus region.** Corollary 6.2 of Arthur 1978 (printed p. 939) states the following. Let
   `T ∈ 𝔞₀⁺` and `H ∈ 𝔞₁^G`, and let `H₁²` be the projection of `H` onto `𝔞₁²`. If
   `σ₁²(H − T) ≠ 0`, then `α(H₁²) > 0` for each `α ∈ Δ₁²`, and `‖H‖ ≤ c'(1 + ‖H₁²‖)`. Arthur 1980,
   p. 96, applies it to `H = H₀(a)`, the height of the torus component of step 2. This `H` lies in
   `𝔞₁` because `a ∈ A₁(ℝ)⁰`. Its component in `𝔞_G` is zero because `a = (n^*)⁻¹ δx b⁻¹` lies
   in `G(𝔸)¹`, so `H ∈ 𝔞₁^G`. Also `T ∈ 𝔞₀⁺` by step 1. Both hypotheses are needed: adding a
   vector of `𝔞_G` to `H` changes neither `σ₁²(H − T)` nor `H₁²`.

   The proof writes `H = H₁² + H₂` with `H₂ ∈ 𝔞₂^G`. For `ϖ ∈ Δ̂₂`, `ϖ(H₂) = ϖ(H) > 0`, by
   Lemma 6.1(iii) and `ϖ(T) > 0`. The roots of `Δ₂` are the restrictions to `𝔞₂` of the
   `α ∈ Δ₁ \ Δ₁²`, and Lemma 6.1(ii) gives `α(H − T) ≤ 0` for these `α`. Hence
   `α(H₂) = α(H − T) − α(H₁²) + α(T) ≤ −α(H₁²) + α(T)`. The printed proof writes a strict
   inequality here; the weak inequality is what Lemma 6.1(ii) gives, and it suffices. Let
   `H_M ∈ 𝔞₂^G` be the point at which these roots take the values `−α(H₁²) + α(T)`. Then
   `H₂ − H_M` lies in the closed negative chamber of `𝔞₂^G`, so it is a nonpositive combination of
   coroots, and `0 < ϖ(H₂) ≤ ϖ(H_M)` for `ϖ ∈ Δ̂₂`. Thus `‖H₂‖` is at most a constant times
   `‖H₁²‖ + max |α(T)|`, the maximum over `α ∈ Δ₁ \ Δ₁²`. These `α(T)` are values at `T` of roots
   in `Δ₁` composed with the projection onto `𝔞₁`, which are forms vanishing on `𝔞_G`. So they are
   bounded on `U`, and one constant `c'` serves every `T ∈ U` beyond the threshold.

   From the corollary, Arthur 1980, p. 96, deduces that `‖a‖` is bounded by a fixed power of
   `e^{β_I(H₀(a))}`. The corresponding step in Arthur 2005, p. 72, is the estimate
   `e^{n‖H_{P₀}(a)‖} ≥ c₁ ‖a‖^{nε}`, with the integer `n` of the proof. With one `c'`, one constant
   and one power serve every `T ∈ U` beyond the threshold.
5. **The operators and the order.** The integer `n` of the proof is chosen from
   `N₁ = N' + N₂` (Arthur 1980, p. 97), where `N₂` is the exponent of step 6, through the power of
   step 4 (p. 96). The operators `X_i` depend only on `n`, `K₀` and the compact set containing
   `b` (step 3). The order `r` is any integer larger than the degrees of the `X_i` (p. 97). Hence
   one `n`, one family `{X_i}` and one `r` serve all of `U`. They give the `ops` and `r` of the
   statement. The bound of Lemma 1.4 is a sum over `i` of the suprema over `y` of
   `‖y‖^{−N} ∫_S |R(X_i)φ(σ, y)| dσ`. Each of these suprema is at most the supremum of the sum
   over `i`. So the bound is at most the number of the `X_i` times the single supremum of the
   statement, and that factor goes into `B`.
6. **The sum over `δ`.** The comparison `‖γx‖^{−N₁} ≤ c₁ ‖x‖^{−N₁}` for `γ ∈ G(F)` and `x` in the
   Siegel set (Arthur 1980, p. 96; Arthur 2005, p. 72) does not involve `T`. What remains is
   bounded by `∑_δ τ̂₁(H₀(δx) − T)` (Arthur 1980, pp. 96–97). Lemma 5.1 of Arthur 1978
   (printed p. 936) bounds `∑_δ τ̂_P(H(δx) − X)` by `c(‖x‖ e^{‖X‖})^N` for all `X ∈ 𝔞_P`, with
   `c` and `N` independent of `X`. The weights in `Δ̂₁` vanish on `𝔞_G`, so `X` may be taken to be
   the projection of `T` onto `𝔞₁^G`. Its norm is bounded by the values at `T` of the roots in
   `Δ₁`, which are bounded on `U`. Hence the constant `c_T` of Arthur 2005, p. 73, and the exponent
   `N₂` can be taken the same for all `T ∈ U`.

Combining the six steps, the constant `B` depends on `T ∈ U` only through the threshold and the
bounds on the `|α(T)|`. Bounding each `|α(T)|` on `U` bounds the projection of `U` onto `𝔞_0^G`,
and every compact set of truncation parameters satisfies the hypothesis. The bound is assumed on
all of `U`, including the points of `U` below the threshold; the estimate concerns only the points
of `U` beyond it.
