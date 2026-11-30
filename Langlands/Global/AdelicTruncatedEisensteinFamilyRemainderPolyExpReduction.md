# Truncated Eisenstein families: the remainder for arbitrary parameters

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderPolyExpReduction` states and
proves the reduction `LocalTruncatedEisensteinFamilyRemainderPolyExpReductionStatement`:

`PolynomialExponentialLimitStatement → LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement →
LocalTruncatedEisensteinFamilyL2ContinuityStatement → LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`.

The theorem `localTruncatedEisensteinFamilyRemainderPolyExpReductionStatement` proves it. The
three hypotheses are Lapid's Lemma 1
([`Langlands.Analysis.PolynomialExponentialLimitStatement`](../Analysis/PolynomialExponentialLimitStatement.md)),
the polynomial exponential form of the remainder `R = J − M` at pairs of parameters in general
position with bounded imaginary parts
([`LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`](AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement.md)),
and the continuity in `L²` of truncated families in the parameter
([`LocalTruncatedEisensteinFamilyL2ContinuityStatement`](AdelicTruncatedEisensteinFamilyL2ContinuityStatement.md)).
The proof is Lapid's second limit (2011, §7, p.325), which passes from parameters in general
position to arbitrary parameters.

## Auxiliary lemmas

- `isOpen_continuousAt_comp_linear`: let `f : X → ℂ` be meromorphic in linear coordinates with
  domain of holomorphy `D` (`IsMeromorphicInCoordinatesOn f D`), and let `L : Y → X` be real
  linear, with `Y` a finite-dimensional real normed space. Then `{y : L y ∈ D}` is open and
  `y ↦ f (L y)` is continuous at every `y` with `L y ∈ D`. Proof: take complex coordinates
  `e : ℂⁿ ≃ X` from a basis. By the definition, `e⁻¹(D)` is open and `f ∘ e` is holomorphic, hence
  continuous, on it. The map `e⁻¹ ∘ L : Y → ℂⁿ` is real linear on a finite-dimensional space,
  hence continuous, and `f ∘ L = (f ∘ e) ∘ (e⁻¹ ∘ L)`.
- `continuous_complexParameterPairing_comp`: for a real linear map `L` from a finite-dimensional
  real normed space to complex parameters and a fixed `H`, the pairing `y ↦ ⟨L y, H⟩` is real
  linear, hence continuous.

The analytic lemmas `exists_polyExp_of_tendsto_on_cone` (Lemma 1 on translated chambers of a
space without topology) and `tendsto_integral_mul_conj_of_eLpNorm` (continuity of `∫ u · conj v`
under convergence in `L²`) are in
[`Langlands.Analysis.PolynomialExponentialCoordinateLimit`](../Analysis/PolynomialExponentialCoordinateLimit.md).

## The proof

The subgroup `K` is the one supplied by the general-position proposition; the `L²` continuity
proposition holds for every `K` with the four conditions and is applied to it. Fix the data of
`LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`, with `C` the compact set of pairs `x`
of coordinates. Write `λ(x) = i e(x.1)` and `λ'(x) = i e(x.2)`; both are real linear in `x`. The
real vector space `V T` is finite-dimensional because `T` is a split torus
(`IsSplitTorus.finite_realCocharacterSpace`).

1. **Open domains.** Applied to `y ↦ E(λ, 1)`, the first auxiliary lemma shows that
   `{y : λ(y) ∈ DE}` is open; likewise for `DE'`. Let `DM₀ = DM` if some coefficient
   `coeff S t a` exists and `DM₀ = Set.univ` otherwise. In the first case the lemma, applied to
   that coefficient, shows that `{y : λ(y) ∈ DM₀}` is open; in the second case this set is
   everything. The coefficient hypotheses hold with `DM₀` in place of `DM`: in the second case
   there is no coefficient to check. Also `DM ⊆ DM₀`. The same construction gives `DM'₀`. Let
   `O` be the open set of pairs `y` with `λ(y) ∈ DE ∩ DM₀` and `λ'(y) ∈ DE' ∩ DM'₀`.
2. **The set `W`.** The pairs with equal central components form the preimage of the submodule
   `relativeRootSpanReal i` under a real linear map, a subspace of a finite-dimensional space, so
   `W` is closed.
3. **A larger compact set.** `C ⊆ O ∩ W`. Choose `δ > 0` with the closed `δ`-neighbourhood of `C`
   in `O` (`IsCompact.exists_cthickening_subset_open`) and set `C' = cthickening δ C ∩ W`. It is
   compact and satisfies the hypotheses of the general-position proposition with `DM₀`, `DM'₀`.
   Apply that proposition to `C'`. This gives `A`, `l`, `c₁`, `bound` and `Z`. Apply the `L²`
   continuity proposition to `E` on the first projection of `C'` and to `E'` on the second
   projection. This gives thresholds `c₂` and `c₃`. The constants of the conclusion are `A`, `l`
   and `c₀ = max c₁ (max c₂ c₃)`.
4. **Continuity at `x`.** Let `x ∈ C` have no vanishing denominator. Each pairing
   `⟨Λ S t t'(λ(y), λ'(y)), H⟩` is continuous in `y` by the second auxiliary lemma, because
   `Λ` is real linear in `y` (`weylParameter` is complex linear, `parameterConj` real linear). So
   each denominator, a finite product of such pairings, is continuous. Each coefficient
   `y ↦ coeff S t a (λ(y))` is continuous at `x` by the first auxiliary lemma, since
   `λ(x) ∈ DM`; likewise for `coeff'`. Hence `y ↦ M(y, T)`, a finite sum of products of
   constants, exponentials of pairings, coefficients and conjugated coefficients, divided by
   denominators that are nonzero at `x`, is continuous at `x` for every `T`.
5. **Approximation.** The denominators are nonzero near `x`. By the density property of `Z`, `x`
   is in the closure of `W ∖ Z`, so it is also in the closure of the set of `y ∈ W ∖ Z` with
   `dist(y, x) < δ` and nonzero denominators. Take a sequence `u_j` in that set converging to
   `x`. Each `u_j` lies in `C'`. The general-position proposition gives, for each `j`, a
   representation `R(u_j, T) = ∑ P e^{λ}` on the chamber `c₁ < α(T)`, with real parts in `A`,
   imaginary parts bounded by `bound`, and count at most `l`.
6. **Convergence.** Fix `T` with `c₀ < α(T)` for all simple roots. The `L²` continuity
   proposition gives `Λ^T E(λ(u_j)) → Λ^T E(λ(x))` and `Λ^T E'(λ'(u_j)) → Λ^T E'(λ'(x))` in `L²`.
   Here `(u_j).1 → x.1` within the first projection of `C'`, and similarly for the second
   projection. By `tendsto_integral_mul_conj_of_eLpNorm`, `J(u_j, T) → J(x, T)`. By step 4,
   `M(u_j, T) → M(x, T)`. Hence `R(u_j, T) → R(x, T)`.
7. **Limit.** `exists_polyExp_of_tendsto_on_cone`, applied with the finite set `A`, the function
   `bound`, the count `l`, and the chamber given by the forms `eval T α` for `α ∈ Δ_0` and the
   constant `c₀`, gives the representation of `R(x, ·)` required by
   `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed page
+ 9): §7, pp.324–325. To prove (2) for arbitrary `(λ, λ')`, Lapid chooses a sequence
`(λ_n, λ'_n)` in general position converging to `(λ, λ')`. He then uses the convergence of `M` and of `J`,
and Lemma 1 for the remainders, whose exponents lie in `A + B_{‖λ_n‖+‖λ'_n‖+l}(i𝔞_0^*)`. Lapid
obtains the convergence of `M` from its smoothness on the imaginary axis (Arthur 1982). Here it
follows from continuity where the denominators do not vanish, the only points at which the
proposition makes a claim.
