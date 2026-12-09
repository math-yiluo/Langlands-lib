# Smooth extension of the stable orbital integral on the diagonal torus

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableSmoothExtension`.

## Setting

`G = productUnitaryGroup ι n p` is the product over `i : ι` of the unitary groups
`U(r_i, n − r_i)` with `r_i = min(p_i, n)`. For angles `θ : TorusAngles ι n = (ι × Fin n → ℝ)`,
`t_θ = torusPoint ι n p θ` is the diagonal torus point with entries `e^{iθ(i,a)}`
(`circlePoint (θ (i, a))`) and `V(θ) = vandermonde ι n θ = ∏_i ∏_{a<b} (e^{iθ(i,a)} − e^{iθ(i,b)})`.
The period box is `unitaryAngleBox ι n = [0, 2π)^{ι × Fin n}` with Lebesgue measure, and
`W = UnitaryWeylGroup ι n = ι → Perm (Fin n)` acts on angles by
`permuteUnitaryAngles w θ (i, a) = θ(i, w_i a)`.

For a measure `μG` on `G`, `c : ℝ` and `f : G → ℂ`, `SO_f(θ) = torusStableOrbital p μG c f θ` is the
stable orbital integral on the diagonal torus (module `UnitaryCartan.TorusIntegration`). When
`μG` is left invariant, `0 < c` and `f` is a test function, at angles with `V(θ) ≠ 0` it equals
`M.stableOrbitalIntegral f` for every `M : StableClassMeasures ι n p μG t_θ c`
(`torusStableOrbital_eq`). For a family of integral weights
`λ : ι → Fin n → ℤ`, `s_λ = torusSchurValue ι n λ` is the torus Schur function (module
`UnitaryCartan.TorusSchurCompleteness`), `χ_λ = unitaryCharacter ι n p λ` the Jacobi–Trudi class
function of the same family on `G` (module `UnitaryCartan.CasimirShift`), and
`β_λ(f) = unitaryCharacterCoeff μG f λ = ∫_G f · conj(χ_λ) dμG` (module
`UnitaryCartan.StableSchurCoefficients`). A family `λ` is dominant when every `λ_i` is
non-increasing (`∀ i, Antitone (λ i)`). For dominant `λ`, `χ_λ` is the restriction to `G` of the
character of the irreducible holomorphic representation of `∏_i GL_n(ℂ)` with highest weight `λ`
(Jacobi–Trudi and Weyl's character formula); this explains the name "character expansion" below
and is not used in the proofs. For non-dominant `λ`, `χ_λ` is in general not a character.

The main theorem assumes the following statements of the Library as hypotheses:

- (i) `UnitaryRegularStableClassMeasuresStatement ι n p` (module `UnitaryCartan.StableClassExistence`):
  stable class measures exist at every regular point, for every Haar measure and `c > 0`;
- `UnitaryCasimirShiftStatement ι n p` (module `UnitaryCartan.CasimirShift`): every test function
  `f` has a test function `f'` with `β_λ(f') = (1 + c(λ)) β_λ(f)` for dominant `λ`, where `c(λ)` is
  `unitaryCasimirEigenvalue λ`, and, with `χ = charpolyCoeffs ι n p` the family of coefficients of
  the characteristic polynomials of the factors, for every smooth `φ` on coefficient families there is a smooth
  `ψ` with `tsupport ψ ⊆ tsupport φ` and `∫_G f' · (φ ∘ χ) dμG = ∫_G f · (ψ ∘ χ) dμG`;
- `TorusSchurCompletenessStatement ι n` (module `UnitaryCartan.TorusSchurCompleteness`): an
  integrable Weyl-invariant function on the box orthogonal to every dominant `s_λ` vanishes almost
  everywhere on the box;
- `TorusSchurOrthogonalityStatement ι n` (module `UnitaryCartan.TorusSchurAnalysis`): for dominant
  `λ, μ`, `∫_box |V|² s_λ conj(s_μ) = N₀` if `λ = μ` and `0` otherwise, with
  `N₀ = (n!)^{|ι|} (2π)^{|ι| n}`;
- `TorusSchurDerivativeBoundStatement ι n` (module `UnitaryCartan.TorusSchurAnalysis`): for every
  `k` there are `C, d` with `‖D^k s_λ(θ)‖ ≤ C (1 + ∑_{i,a} |λ_{i a}|)^d` for all dominant `λ` and
  all `θ`.

## Definitions

- `torusSchurNorm ι n = (n!)^{|ι|} (2π)^{|ι| n}`: the constant `N₀` of the orthogonality relations.
- `stableCharacterCoeff p μG c f λ = (|W| / (c N₀)) β_λ(f)`: the coefficient `a_λ`.
- `stableCharacterExpansion p μG c f θ = ∑'_λ a_λ s_λ(θ)`: the sum (`tsum`) over the subtype of
  dominant families `λ`.

## Main results

- `unitaryStableSmoothExtensionStatement_of`: assuming the five statements listed above,
  `UnitaryStableSmoothExtensionStatement ι n p` holds. That is, for every Haar measure `μG` on `G`,
  `c > 0` and test function `f` with `HasNonEllipticStableVanishing ι n p μG c f`, there is a smooth
  (`ContDiff ℝ ∞`) function `F` on the angles with `F(θ) = M.stableOrbitalIntegral f` for every `θ`
  with `V(θ) ≠ 0` and every `M : StableClassMeasures ι n p μG t_θ c`. The function is
  `F = stableCharacterExpansion p μG c f`. This is the case `G = ∏_i U(r_i, n − r_i)` of Shelstad
  (1983), Lemma 2.9.2, which assumes the vanishing (2.9.1).
- `torusStableOrbital_eq_stableCharacterExpansion`: assuming the five statements, for a Haar measure
  `μG`, `0 < c` and a test function `f` with the smooth non-elliptic vanishing property
  (`HasSmoothNonEllipticCoeffVanishing ι n p μG f`, module `UnitaryCartan.EllipticRestriction`),
  `SO_f(θ) = stableCharacterExpansion p μG c f θ` whenever `V(θ) ≠ 0`.
- `contDiff_stableCharacterExpansion`: assuming the Casimir shift statement and the derivative
  bound statement, for a Haar measure `μG`, any `c` and a test function `f` with the smooth
  non-elliptic vanishing property, the character expansion is smooth.

## Auxiliary results

- `circlePoint_zpow` (`(e^{ix})^m = e^{imx}` for `m : ℤ`), `prod_circlePoint`
  (`∏_k e^{ix_k} = e^{i ∑_k x_k}`), `circlePoint_sub_int_mul_two_pi` (`e^{i(x − 2πk)} = e^{ix}` for
  `k : ℤ`).
- `contDiff_eval_mvPolynomial`: evaluating a complex multivariate polynomial at smooth functions
  gives a smooth function.
- `contDiff_torusSchurValue`: every `s_λ` is smooth.
- `torusSchurValue_permute`: `s_λ(wθ) = s_λ(θ)` for `w : W`.
- `torusSchurValue_congr`, `vandermonde_congr`, `stableCharacterExpansion_congr`: these functions
  depend on `θ` only through the circle points `e^{iθ(i,a)}`.
- `norm_vandermonde_permute`: `‖V(wθ)‖ = ‖V(θ)‖`.
- `stableCharacterExpansion_permute`: the character expansion is `W`-invariant.
- `summable_inv_one_add_abs_sq`: `∑_{z ∈ ℤ} (1 + |z|)^{-2} < ∞`.
- `summable_prod_apply`: if `u ≥ 0` is summable on a type `α`, then `x ↦ ∏_r u(x_r)` is summable on
  `κ → α` for a finite type `κ`.
- `prod_one_add_sq_le_pow`: `∏_{i,a} (1 + x_{i a})² ≤ (1 + ∑_{i,a} x_{i a})^{2|ι|n}` for `x ≥ 0`.
- `summable_inv_one_add_sum_abs_pow`: `∑_{λ ∈ ℤ^{ι × n}} (1 + ∑_{i,a} |λ_{i a}|)^{-2|ι|n} < ∞`.
- `torusSchurNorm_ne_zero`: `N₀ ≠ 0`.
- `exists_stableCharacterExpansion_bound`: under the hypotheses of
  `contDiff_stableCharacterExpansion`, there are summable `v_k` on the dominant families with
  `‖D^k(a_λ s_λ)(θ)‖ ≤ v_k(λ)` for all `k`, `λ`, `θ`.
- `integrableOn_unitaryAngleBox_of_continuous`: continuous functions are integrable on the box.
- `measurableSet_unitaryAngleBox`: the box is measurable.
- `ae_eq_zero_of_ae_restrict_unitaryAngleBox`: a function that depends only on the circle points
  `e^{iθ(i,a)}` and vanishes almost everywhere on the box vanishes almost everywhere on
  `ℝ^{ι × Fin n}`.

## Proofs

**Smoothness of `s_λ`.** Each factor of `s_λ` is
`(∏_a e^{iθ(i,a)})^{m_i} · J_i(e^{iθ(i,·)})` with `J_i` a Jacobi–Trudi polynomial. The first part is
`e^{i m_i ∑_a θ(i,a)}`, a smooth function, and the second is a polynomial in the smooth functions
`e^{iθ(i,a)}` (`contDiff_eval_mvPolynomial`, by induction on the polynomial).

**Weyl invariance of `s_λ`.** On the diagonal torus `s_λ(θ) = χ_λ(t_θ)` (`unitaryCharacter_torusPoint`)
and `χ_λ` is a function of the characteristic polynomial coefficients
(`unitaryCharacter_eq_coeffCharacter`). The points `t_θ` and `t_{wθ}` are stably conjugate
(`isStablyConjugate_permuteUnitaryAngles`), so their factors have equal characteristic polynomials.
The proof uses the group with all `p_i = 0`; `s_λ` does not depend on `p`.

**Summability.** For `x : κ → α` and a finite set `s` of such functions, the sum of `∏_r u(x_r)`
over `s` is at most the sum over the product of the coordinate projections of `s`, which is
`∏_r ∑_{a ∈ s_r} u(a) ≤ (∑' u)^{|κ|}` (`Finset.prod_univ_sum`); a nonnegative family with bounded
finite sums is summable. Applied twice with `u(z) = (1 + |z|)^{-2}` (bounded by `z^{-2}` off `0`),
this gives the summability of `∏_{i,a} (1 + |λ_{i a}|)^{-2}`. Since every `|λ_{i a}| ≤ S = ∑ |λ|`,
`∏_{i,a} (1 + |λ_{i a}|)² ≤ (1 + S)^{2|ι|n}`, and the comparison test gives
`summable_inv_one_add_sum_abs_pow`.

**Smoothness of the expansion.** Put `M = 2|ι|n`. By the derivative bound there are `C_k, d_k` with
`‖D^k s_λ‖ ≤ C_k (1 + S)^{d_k}`. By `exists_character_decay` (module `UnitaryCartan.CharacterDecay`,
which uses the Casimir shift, the derivative bound and the smooth non-elliptic vanishing) there is
`D_k` with `‖β_λ(f)‖ (1 + S)^{d_k + M} ≤ D_k`. Hence
`‖D^k(a_λ s_λ)(θ)‖ ≤ ‖|W| / (c N₀)‖ · max(C_k, 0) · D_k · (1 + S)^{-M} = v_k(λ)`, summable over the dominant
families by `summable_inv_one_add_sum_abs_pow` restricted to the subtype. Mathlib's `contDiff_tsum`
then gives smoothness of `∑'_λ a_λ s_λ`.

**The expansion equals the stable orbital integral.** Let `h(θ) = |V(θ)|² (SO_f(θ) − F(θ))` with `F`
the character expansion.

1. `h` is integrable on the box: `|V|² SO_f` is (`integrableOn_vandermonde_sq_mul_torusStableOrbital`,
   using (i)), and `|V|² F` is continuous on the compact closure `[0, 2π]^{ι × Fin n}`.
2. `h` is `W`-invariant by `norm_vandermonde_permute`, `torusStableOrbital_permute` and
   `stableCharacterExpansion_permute`.
3. For dominant `μ`, `∫_box h conj(s_μ) = 0`. Indeed
   `∫_box |V|² SO_f conj(s_μ) = (|W|/c) β_μ(f)`
   (`setIntegral_vandermonde_sq_mul_torusStableOrbital_mul_conj`, using (i) and the smooth
   non-elliptic vanishing). Here `conj(s_μ)` is bounded by the derivative bound with `k = 0`, so the
   integrand is integrable. On the other side, `|V|² F conj(s_μ) = ∑'_λ (a_λ s_λ)(|V|² conj(s_μ))`
   pointwise. The integrals of the norms of the terms are at most `v_0(λ) ∫_box |V|² |s_μ|`, a
   summable family. So the integral and the sum commute
   (`integral_tsum_of_summable_integral_norm`), and by orthogonality only `λ = μ` contributes,
   giving `a_μ N₀ = (|W|/c) β_μ(f)`. The difference is `0`.
4. By the completeness statement, `h = 0` almost everywhere on the box.
5. `h` depends only on the circle points: `V`, `SO_f` (`torusStableOrbital_congr`) and `F` do. For
   each `k : ι × Fin n → ℤ`, translation by `2πk` preserves Lebesgue measure, so almost every `θ`
   satisfies `h(θ − 2πk) = 0` whenever `θ − 2πk` lies in the box. Taking the countable intersection
   over `k` and choosing `k_{i a} = ⌊θ(i,a)/2π⌋` (`toIcoDiv`) shows that `h = 0` almost everywhere
   on `ℝ^{ι × Fin n}` (`ae_eq_zero_of_ae_restrict_unitaryAngleBox`).
6. On the open set `{V ≠ 0}`, `h` is continuous (`contDiffOn_torusStableOrbital` and the
   smoothness of `F`), and Lebesgue measure charges every nonempty open set, so `h = 0` on
   `{V ≠ 0}` (`Measure.eqOn_open_of_ae_eq`). Dividing by `|V(θ)|² ≠ 0` gives `SO_f(θ) = F(θ)`.

**Main theorem.** The vanishing `HasNonEllipticStableVanishing ι n p μG c f` implies the smooth
non-elliptic vanishing property, by `hasNonEllipticCoeffVanishing` (module
`UnitaryCartan.NonEllipticVanishing`, using (i)) and `HasNonEllipticCoeffVanishing.smooth`. Take
`F = stableCharacterExpansion p μG c f`: it is smooth, and for `V(θ) ≠ 0` and
`M : StableClassMeasures ι n p μG t_θ c`, `F(θ) = SO_f(θ) = M.stableOrbitalIntegral f` by the
previous result and `torusStableOrbital_eq`.

## Reference

- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*,
  Publ. Math. Univ. Paris VII 15 (1983), Lemma 2.9.2 (p. 2.19), with the vanishing (2.9.1)
  (p. 2.18). The proof here does not follow Shelstad's argument. Shelstad reduces to a simply
  connected semisimple group and shows that a smooth Weyl anti-invariant function on the compact
  Cartan subgroup is smoothly divisible by the Weyl denominator, by rearranging its Fourier series.
  The proof here instead expands `SO_f` itself in the torus Schur functions, at the regular angles:
  the coefficient of `s_λ` is the integral of `SO_f conj(s_λ)` against the weight `|V|² dθ` on
  the period box, divided by `N₀`. These coefficients come from the elliptic Weyl integration
  formula `ellipticWeylFormula`, which is derived in the Library, through
  `setIntegral_vandermonde_sq_mul_torusStableOrbital_mul_conj`. The Casimir operator gives their
  rapid decay. The weighted function `|V|² (SO_f − F)` enters only the completeness argument.
