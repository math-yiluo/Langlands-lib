# Truncated Eisenstein families: the remainder in general position

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement` states
one proposition, `Langlands.Global.LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`.
The file states the proposition and does not prove it.

## The proposition

The binders are those of
[`LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`](AdelicTruncatedEisensteinFamilyRemainderPolyExpStatement.md),
copied word for word up to the end of its `let` definitions. They are explained in the Markdown
of that proposition. In short, there is a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` such that the following holds for all
`D`, `hρ`, `hK₀`, `hK` and all data of that proposition's second conjunct except the cone
generators. These data include two holomorphic families `E = ∑_l b_l E_P(v_l)` and
`E' = ∑_l b'_l E_{P'}(v'_l)` with domains of holomorphy `DE`, `DE'`, the expansions of the
intertwined families with domains `DM`, `DM'`, and a compact set `C` of pairs of coordinates
with equal central components and parameters in `DE ∩ DM`, `DE' ∩ DM'`. Here `J(T)` is the
integral over `G(F) \ G(𝔸)¹` of `ΛE T (i e(x.1)) · conj (ΛE' T (i e(x.2)))`, `M(T)` is
`mainTerm T (i e(x.1)) (i e(x.2))`, and `denom S t t'` are the denominators of the main term.

Let `W` be the set of pairs `x ∈ ℝ^{n_J} × ℝ^{n_{J'}}` with equal central components, that is,
with `restrictToTorus F i ν J.roots (e J x.1) − restrictToTorus F i ν J'.roots (e J' x.2)` in
`relativeRootSpanReal i`. This is the first condition imposed on the points of `C`. The
conclusion is that there are

- a finite set `A` of real linear forms on `V T`, each nonzero and of the form
  `∑_{α ∈ Δ_0} y_α · eval T α` with all `y_α ≤ 0`, exactly as in
  `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`;
- an integer `l`, a constant `c₀` and a function `bound : V T → ℝ`;
- a set `Z ⊆ ℝ^{n_J} × ℝ^{n_{J'}}` of excluded pairs,

with the following two properties.

1. Every `x ∈ W` lies in the closure, for the product topology, of `{y ∈ W : y ∉ Z}`. So `W ∖ Z`
   is dense in `W`.
2. For every `x ∈ C` with `x ∉ Z` at which no denominator `denom S t t'` vanishes, there are
   `p`, exponents `λ_j : V T →ₗ[ℝ] ℂ` (`lam j`), degrees `deg_j` and functions
   `P_j ∈ polynomialFunctions (V T) (deg_j)`, `j < p`, with
   - the real part `v ↦ Re λ_j(v)` of every exponent in `A`,
   - `|Im λ_j(v)| ≤ bound v` for all `j` and all `v ∈ V T`,
   - `∑_j (deg_j + 1) ≤ l`,
   - `J(T) − M(T) = ∑_j P_j(T) e^{λ_j(T)}` for every `T ∈ V T` with `c₀ < α(T)` for all simple
     relative roots `α`.

The data `A`, `l`, `c₀`, `bound` and `Z` are chosen after `C` and do not depend on `x`.

**The bound on the imaginary parts.** `V T` is a finite-dimensional real vector space, but it
carries no norm under the imports of this module, so the bound is a function. For a norm `‖·‖` on
`V T`, the condition `|Im λ(v)| ≤ ρ‖v‖` for all `v` says that `Im λ` lies in the closed ball of
radius `ρ` of the dual norm. Conversely, if `|Im λ(v)| ≤ bound v` for all `v`, evaluation on a
basis bounds `Im λ` in every norm. So the condition says that the imaginary parts of all
exponents, for all `x ∈ C ∖ Z`, lie in one bounded subset of the real dual of `V T`.

**Comparison with `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`.** The conclusion at a
point `x` is that proposition's conclusion with the imaginary parts of the exponents bounded in
addition. It is asserted only for `x ∉ Z`, and `l`, `A`, `c₀` have the same meaning. Neither
proposition implies the other directly.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed page
+ 9):

- §3, p.313: Proposition 1 and formula (2). §5.1, p.318: `T` always denotes a sufficiently regular
  element of the positive chamber of `𝔞_0^G`.
- §4, pp.315–316: polynomial exponential functions, the multiset of exponents with each `λ`
  counted `deg P_λ + 1` times, the classes `PE^V_{≤ l}(A)` and Lemma 1, which says that for
  compact `A` these classes are closed under pointwise limits.
- §5, p.321: Lemma 5. Part (1) writes the truncated inner product as an alternating sum of the
  inner products `I_Q` of constant terms. Part (2) says that `I_P` is polynomial exponential in `T`
  outside the singular hyperplanes.
- §6, pp.321–323: Proposition 4 and the decomposition (12) of the constant terms into the parts
  `M_Q` and `E_Q`. Corollary 2 bounds the number of exponents of `M_Q(φ, λ)` and `E_Q(φ, λ)` and
  puts them in the ball of radius `‖λ‖ + k`. Their real parts, for imaginary `λ`, lie in finite
  subsets of the closed negative cone, and the second set does not contain `0`. Proposition 5
  says that if `P` or `P'` is proper, then for `λ, λ'` in general position the regularized
  integral of `E_P(φ, λ) · conj(E_{P'}(φ', λ'))` over `G \ G(𝔸)¹` vanishes.
- §7, pp.323–324: `J = J_1(T, ω) + J_2(T, ω)` for `ω` in general position, and (14), which puts
  `J_2(T, ω)` in `PE_{≤ l}(A + B_{‖ω‖+‖λ‖+‖λ'‖+l}(i𝔞_0^*))` with `0 ∉ A` finite and `A`, `l`
  independent of `λ`, `λ'` and `ω`. Then: "Assume first that `(λ, λ')` is in general position."
  For such `(λ, λ')`, Proposition 5 shows that `J_1(T, ω)` is holomorphic at `ω = 0` with value
  `M(T)`, and Lemma 1, applied to `J_2(T, ω_n)` for a sequence `ω_n → 0` in `i𝔞_0^*`, gives
  `R(T) ∈ PE_{≤ l}(A + B_{‖λ‖+‖λ'‖+l}(i𝔞_0^*))`. Lapid concludes: "This gives the relation (2)
  for `λ, λ'` in general position."

## Derivation

The proposition is the intermediate result of Lapid's §7 quoted in the last item, read for the
data of `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`.

- **Exponents.** For `(λ, λ')` in general position, Lapid's argument gives
  `R(T) ∈ PE_{≤ l}(A + B_{‖λ‖+‖λ'‖+l}(i𝔞_0^*))`, with `A` a finite subset of the closed negative
  cone not containing `0` and `A`, `l` independent of the parameters. Exponents in
  `A + B_ρ(i𝔞_0^*)` have real parts in `A` and imaginary parts in the ball `B_ρ(i𝔞_0^*)`. The
  parameters `i e(x.1)`, `i e(x.2)` stay in a bounded set for `x ∈ C`, so one radius `ρ` serves
  for all `x ∈ C`. On `V T` this gives `bound v = ρ' ‖v‖` for a norm on `V T` and a constant `ρ'`.
  The count `∑_j (deg_j + 1) ≤ l` and the polynomial exponential form on `V T` correspond to
  Lapid's as explained in the Markdown of `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`.
- **Families, central parameter and threshold.** The passage from one inducing vector to the
  holomorphic combinations `E`, `E'`, the treatment of the common central component, and the
  threshold `c₀` are exactly as explained in the Markdown of
  `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` (section *Derivation for holomorphic
  families*).
- **The excluded set.** Lapid does not list the parameters excluded by "general position". In
  his argument they lie on the singular hyperplanes of the Eisenstein series and of the
  intertwining operators (the hypothesis of Corollary 2 and of the decomposition (12)). They also
  include the parameters at which the proof of Proposition 5 fails: where one of the affine
  functionals `⟨Λ + conj(Λ'), ϖ^∨⟩` in that proof is degenerate, or where the local invariant forms it
  excludes exist. The coefficients `b_l`, `b'_l` are entire, so they add no exceptions. Lapid
  treats each of these conditions as excluding a closed set with empty interior in his parameter space
  `i(𝔞_P^G)^* × i(𝔞_{P'}^G)^*`. Each point of `W` has a pair of coordinates in that space and a
  common central component. The linear map that forgets the central component is surjective, so
  the preimage in `W` of a closed set with empty interior again has empty interior. The
  proposition records only this consequence: `Z` is some set whose complement is dense in `W`.

## Role

Lapid derives relation (2) for arbitrary parameters from the case of general position by a
second limit (p.325). With this proposition the argument runs as follows for a compact set `C`
of the data of `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`.

- *Domains.* If some coefficient `coeff S t a` exists, its hypothesis
  `IsMeromorphicInCoordinatesOn (coeff S t a) DM` makes `DM` open in linear coordinates. If
  none exists (for example when `k = 0`), the hypotheses on the coefficients are vacuous and
  remain true with `DM` replaced by `Set.univ`, the main term does not involve `DM`, and the
  points of `C` still satisfy the domain condition. So, after this replacement where needed,
  `DM` and likewise `DM'` are open in coordinates, as are `DE` and `DE'`. The set of pairs whose
  parameters lie in `DE ∩ DM` and `DE' ∩ DM'` is then open, and `W` is closed.
- *A larger compact set.* Choose `δ > 0` such that the closed `δ`-neighbourhood of `C` lies in
  that open set, and let `C'` be the intersection of this neighbourhood with `W`. Then `C'` is
  compact, its points satisfy the hypotheses on the compact set, and `C'` contains
  `{y ∈ W : dist(y, x) < δ}` for every `x ∈ C`. The proposition is applied to `C'`, not to `C`;
  this fixes `A`, `l`, `c₀`, `bound` and `Z`.
- *Approximation.* For `x ∈ C` at which no denominator vanishes, the denominators are continuous
  and so nonzero near `x`. Since `W ∖ Z` is dense in `W`, there are points `x_n ∈ W ∖ Z` with
  `dist(x_n, x) < δ` and nonzero denominators, converging to `x`. They lie in `C'`, so the
  proposition gives the polynomial exponential form of `R(x_n, ·)` with the data fixed above.
- *Limit.* `J(x_n, T) → J(x, T)` by the continuity of the truncated families in the parameters,
  and `M(x_n, T) → M(x, T)` because the main term is continuous where its denominators do not
  vanish. Lapid's Lemma 1 then applies to the remainders. Its hypothesis needs a compact set of
  exponents, which is why this proposition bounds the imaginary parts: the exponents of all
  `R(x_n, ·)` lie in the compact set of linear forms with real part in `A` and imaginary part
  bounded by `bound`. The limit is the polynomial exponential form of
  `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` at `x`, with the same `A` and `l`.
