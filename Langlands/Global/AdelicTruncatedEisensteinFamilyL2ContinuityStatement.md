# Truncated Eisenstein families: continuity of the truncations in `L²`

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyL2ContinuityStatement` states one
proposition, `Langlands.Global.LocalTruncatedEisensteinFamilyL2ContinuityStatement`. The file
states the proposition and does not prove it.

## The proposition

The binders are those of
[`LocalTruncatedEisensteinFamilyLocallyUniformL2Statement`](AdelicTruncatedEisensteinFamilyLocallyUniformL2Statement.md),
copied word for word up to the end of its `let` definitions. They are explained in the Markdown of
that proposition. The proposition quantifies over every number field `F`, connected reductive `G`,
maximal split torus `i` and generic cocharacter `ν`. It then quantifies over every subgroup `K` of
`G(𝔸)` with the four conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`
(`IsMaximalCompactSubgroup F G K`, positive-torus compatibility, and the Iwasawa decompositions
through `hK₀` and `hK`). Finally it quantifies over a holomorphic family `E = ∑_l b_l E_P(v_l)`
with domain of holomorphy `DE`, linear coordinates `e : ℝⁿ ≃ 𝔞_P^*` and a compact set `C ⊆ ℝⁿ`
with `i e(x) ∈ DE` for all `x ∈ C`. With `μQ` the measure on `G(F) \ G(𝔸)¹` induced by `μ₁` and
`ΛE T x = Λ^T E(i e(x))` (the truncation `normOneTruncation` with respect to `K`, evaluated at a
representative of each coset), the conclusion is:

there is `c₀` such that for every `T ∈ V T` with `c₀ < β(T)` for all simple relative roots `β`
and every `x ∈ C`,

- `ΛE T x ∈ L²(G(F) \ G(𝔸)¹, μQ)` (`MemLp (ΛE T x) 2 μQ`), and
- the `L²` norm `eLpNorm (ΛE T y − ΛE T x) 2 μQ` tends to `0` as `y` tends to `x` within `C`
  (along the filter `𝓝[C] x`).

So, for each sufficiently regular `T`, `x ↦ Λ^T E(i e(x))` is a continuous map from `C` to
`L²(G(F) \ G(𝔸)¹)`. Square integrability at the points of `C` is part of the conclusion, as in
`LocalTruncatedEisensteinFamilyLocallyUniformL2Statement`. Like that proposition, this one holds
for every `K` with the four conditions, not only for one.

## Sources

- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85): Lemma 1.4
  (pp. 95–96) and its proof (pp. 96–97). For a Siegel set `𝔖` in `G(𝔸)¹`, positive integers `N'`,
  `N` and an open compact subgroup `K_0` of `G(𝔸_f)`, there are a finite set `{X_i}` in
  `𝒰(𝔤(ℝ)¹ ⊗ ℂ)` and a positive integer `r` with the following property. For every measure space
  `(S, dσ)`, every measurable function `φ(σ, x)` from `S` to `C^r(G(ℚ) \ G(𝔸)¹ / K_0)` and every
  `x ∈ 𝔖`,
  `∫_S |Λ^T φ(σ, x)| dσ ≤ ∑_i sup_{y ∈ G(𝔸)¹} (∫_S |R(X_i)φ(σ, y)| dσ · ‖y‖^{−N}) · ‖x‖^{−N'}`.
- J. Arthur, *An introduction to the trace formula*, in: J. Arthur, D. Ellwood, R. Kottwitz
  (eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4
  (2005), registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page =
  printed page + 12): Proposition 13.2 (b) (p. 71), the same estimate in the form (13.5)–(13.6),
  for the suitably regular points `T ∈ 𝔞_0^+` for which `Λ^T` is defined (p. 68).
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9).
  The Working hypothesis (p. 312) says the following. For `φ ∈ 𝒜²_P` and `λ_0 ∈ 𝔞^*_{P,ℂ}` there
  are an open neighbourhood `N` of `λ_0` and integers `n`, `m` such that
  `[∏_{α ∈ R(T_M, U)} ⟨λ − λ_0, α^∨⟩]^m E(·, φ, λ)` is a holomorphic function from `N` to the
  Fréchet space of smooth functions on `G \ G(𝔸)` with finite norms
  `sup_{g ∈ 𝔖} |[R(X)f](g)| ‖g‖^{−n}`, `X ∈ 𝒰(𝔤_ℂ)`. On p. 325, in the second limit of the proof
  of Proposition 1, Lapid writes: "by the properties of the truncation operator, we also have
  `lim_{n→∞} J(λ_n, λ'_n, T) = J(λ, λ', T)`". Here `J` is the inner product of the truncated
  Eisenstein series.

## Derivation

The proposition is derived from these sources; none of them states it in this form. The
argument is the one given in the Markdown of
`LocalTruncatedEisensteinFamilyLocallyUniformL2Statement` for the `L²` bound, applied to
differences.

- *Common level.* As there, the forms `E(λ)`, `λ ∈ DE`, are right invariant under one open
  compact subgroup `K_0` of `G(𝔸_f)`.
- *Continuity in the Fréchet space.* As there, the Working hypothesis and the cancellation of the
  root factors show that near each point `λ_0` of `DE` the map `λ ↦ E(λ)` is holomorphic with
  values in the Fréchet space of the Working hypothesis for one growth exponent `n_0`: the
  smooth functions `f` with `sup_{g ∈ 𝔖} |[R(X)f](g)| ‖g‖^{−n_0}` finite for every `X ∈ 𝒰(𝔤_ℂ)`,
  where `𝔖` is a Siegel set with `G(F)𝔖 = G(𝔸)`. For the finite family `E = ∑_l b_l E_P(v_l)`,
  one exponent `n_0` serves for all the `v_l` near `λ_0 = i e(x)`. In particular the map is
  continuous at `i e(x)` in this space: for every `X`, the seminorm
  `sup_{g ∈ 𝔖} |R(X)(E(i e(y)) − E(i e(x)))(g)| ‖g‖^{−n_0}` tends to `0` as `y → x` in `C`.
  Only this fixed exponent is used; the seminorms with other weights need not tend to `0`.
- *From the Siegel set to `G(𝔸)¹`.* Arthur's estimate has suprema over all of `G(𝔸)¹`. The
  differences `φ = E(i e(y)) − E(i e(x))` and their derivatives `R(X)φ` are left invariant
  under `G(F)`, and there is a constant `c_1` with `‖γg‖^{−n_0} ≤ c_1 ‖g‖^{−n_0}` for
  `γ ∈ G(F)` and `g ∈ 𝔖` (Arthur 1980, p.96). Writing a point of `G(𝔸)¹` as `γg` with
  `g ∈ 𝔖` therefore gives
  `sup_{y ∈ G(𝔸)¹} |R(X)φ(y)| ‖y‖^{−n_0} ≤ c_1 sup_{g ∈ 𝔖} |R(X)φ(g)| ‖g‖^{−n_0}`.
- *Rapid decay of the differences.* The truncation is linear. Arthur's estimate (Lemma 1.4,
  with `N = n_0` and any `N'`, and a one-point measure space), applied to `φ`, gives
  `|Λ^T E(i e(y))(g) − Λ^T E(i e(x))(g)| ≤ ε(y) ‖g‖^{−N'}` for `g` in a Siegel set. Here
  `ε(y)` is the finite sum over the operators `X_i` of Lemma 1.4 of the suprema of the previous
  step, so `ε(y) → 0` as `y → x`.
- *Convergence in `L²`.* `G(F) \ G(𝔸)¹` is covered by the image of a Siegel set, on which
  `‖g‖^{−2N'}` is integrable for `N'` large. So `∫ |Λ^T E(i e(y)) − Λ^T E(i e(x))|² dμQ ≤
  c ε(y)²` tends to `0`. The same estimate for `E(i e(x))` itself gives square integrability.

The threshold `c₀` is the regularity of `T` for which Arthur's estimate is available: Arthur 2005,
Proposition 13.2(b), states it for suitably regular `T`. The Library's
`Langlands.Global.ArthurTruncation.exists_isNormOneFamilyEstimate` (module
`Langlands.Global.ArthurNormOneFamilyEstimateProof`) proves the estimate in the form
(13.5)–(13.6) at every `T` beyond a threshold, for every `K` with
`IsIwasawaCompact (Standard.parabolicHom i ν ∅) K`, which the hypothesis `hK₀` provides. The
proposition allows `c₀` to depend on `C`.

**The compact subgroup `K`.** The truncation and the family estimate involve `K` only through
`hK₀`. The moderate-growth input depends on `K`. It is moved from a subgroup at which the Working
hypothesis is available to an arbitrary `K` with the four conditions by the two changes of compact
subgroup described in the section *The compact subgroup `K`* of the Markdown of
`LocalTruncatedEisensteinFamilyLocallyUniformL2Statement`: an archimedean conjugation and a finite
change. Both write the family for `K`, after right translation by a fixed element, as a family
for the other subgroup with the same domain `DE` and entire coefficients. So holomorphy into the
Fréchet space, and with it the continuity used above, passes from one family to the other. The
qualification stated there for the factorization condition of Mœglin–Waldspurger I.1.4(ii)
applies here in the same way.

## Role

Lapid's second limit (p.325) uses the continuity of the inner product
`J(x, T) = ∫ Λ^T E(i e(x.1)) · conj(Λ^T E'(i e(x.2))) dμQ` of two truncated families in the
parameters. If `Λ^T E(i e(y_1))` and `Λ^T E'(i e(y_2))` converge in `L²` to `Λ^T E(i e(x.1))` and
`Λ^T E'(i e(x.2))`, then their `L²` inner products converge, since the inner product is continuous
on `L² × L²`. The proposition, applied to `E` on the first projection of a compact set of pairs
and to `E'` on the second, supplies exactly these convergences.
