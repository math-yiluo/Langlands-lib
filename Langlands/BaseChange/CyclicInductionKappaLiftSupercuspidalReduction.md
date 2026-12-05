# Reduction: `κ`-lifts of supercuspidals with trivial stabilizer are supercuspidal

The module `Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalReduction` defines the
proposition `CyclicInductionKappaLiftSupercuspidalReductionStatement.{u, v, uV, uW}` and proves
it as `cyclicInductionKappaLiftSupercuspidal_of_inputs`. The proposition states that
`CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW}` (Henniart–Herb 1995,
Proposition 5.5, for trivial stabilizer) follows from four statements:

1. `CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}` (Henniart–Herb 5.3,
   Corollary 2): an irreducible `κ`-lift of an irreducible square-integrable representation is
   tempered;
2. `CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW}` (Henniart–Herb 5.1,
   Theorem (b), with `τ' = τ̌`): `L(s, π × π̌) = ∏_{k < d} L(s, τ × (τ ∘ σ₀^k)ˇ)`, in the form
   `P = ∏_k Q_k(X^f)` with `q_E = q_F^f`;
3. `RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityStatement.{u, uV}` (JPSS 1983,
   (8.1), (8.2) and (8.4)): an irreducible tempered `π` of `GL_n(F)`, `n > 0`, whose self-pair
   L-polynomial `P` has `1` as a root of multiplicity at most one and `P(q_F) ≠ 0` is
   supercuspidal;
4. `RankinSelberg.LocalFieldSupercuspidalPairPolesStatement.{v, uW, uW}` (JPSS 1983,
   (8.1)(ii)): for irreducible square-integrable supercuspidal `τ`, `τ'` of `GL_m(E)`, the
   L-polynomial `Q` of `τ × τ̌'` has `Q(q_E) ≠ 0`, `Q.rootMultiplicity 1 ≤ 1`, and
   `Q(1) = 0` exactly when `τ ≅ τ'`.

Statements 2, 3 and 4 are in the modules
`Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorStatement` and
`Langlands.Representation.RankinSelberg.LocalFieldSelfPairPoleStatements`; statement 1 is in
`Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement`. This module does not
prove any of them.

## Helper theorems

Over a nonarchimedean local field `K` given by instances:

- `determinantNorm_ofInstances_eq`: `(LocalFieldData.ofInstances K).determinantNorm n` is
  `JacquetLanglands.determinantNorm K n`; both are `g ↦ |det g|` for the residue-normalized
  absolute value (`TwistedLocalDescent.normalizedAbs_ofInstances`).
- `isOpen_ker_realPowerCharacter_determinantNorm`: the kernel of `g ↦ |det g|^s` is open in
  `GL_n(K)`.
- `isAdmissible_realPowerTwist_determinantNorm_iff` and
  `isSupercuspidal_realPowerTwist_determinantNorm_iff`: the twist by `|det|^s` preserves and
  reflects admissibility and supercuspidality. They specialize `isAdmissible_twist_iff` and
  `isSupercuspidal_twist_iff`; for the latter, the kernel of `|det|^s` contains every element
  of determinant `1`.

## The proof of `cyclicInductionKappaLiftSupercuspidal_of_inputs`

Given the four statements and the data of the target (`τ` irreducible supercuspidal of
`GL_m(E)`, isomorphic to none of `τ ∘ σ₀^k`, `0 < k < d`, and an irreducible admissible
`κ`-lift `π` of `τ`):

1. **Unitary twist.** `E` has characteristic zero (`charZero_of_algebra`). By
   `exists_isSquareIntegrable_realPowerTwist` there is `t : ℝ` such that
   `τ₀ = |det|^t ⊗ τ` is irreducible and square-integrable. Put `π₀ = |det|^t ⊗ π`. Then `π₀`
   is irreducible and admissible, `τ₀` is supercuspidal, and `π₀` is a `κ`-lift of `τ₀`
   (`IsKappaLift.realPowerTwist`).
2. **Temperedness and the L-identity.** Statement 1 makes `π₀` tempered. Statement 2 gives
   `ψF`, `νF`, `ψE`, `νE`, `f` with `q_E = q_F^f`, and polynomials `P`, `Q_k` with
   `L(s, π₀ × π̌₀) = 1 / P(q_F^{-s})`, `L(s, τ₀ × (τ₀ ∘ σ₀^k)ˇ) = 1 / Q_k(q_E^{-s})` for
   `k < d`, and `P = ∏_{k < d} Q_k(X^f)`.
3. **Poles of the factors.** Each `τ₀ ∘ σ₀^k` is irreducible, supercuspidal
   (`isSupercuspidal_comp_entrywiseAut`) and square-integrable
   (`isSquareIntegrable_comp_continuousMulEquiv_of`), so statement 4 applies to
   `(τ₀, τ₀ ∘ σ₀^k)`: `Q_k(q_E) ≠ 0`, `Q_k.rootMultiplicity 1 ≤ 1`, and `Q_k(1) = 0` only if
   `τ₀ ≅ τ₀ ∘ σ₀^k`. For `0 < k < d` that is impossible: twisting such an isomorphism by
   `|det|^{-t}` (`realPowerTwistEquiv`, `realPowerTwist_comp_entrywiseAut`,
   `realPowerTwist_neg_cancel`) would give `τ ≅ τ ∘ σ₀^k`.
4. **Self-pair of `π₀`.** `f ≠ 0`, since `q_E > 1`. The factors `Q_k(X^f)` are nonzero
   because `P` is (`IsPadicRankLPolynomial.ne_zero`). By
   `RankinSelberg.lPolynomialPoleOrderAtZero_prod`, the multiplicity of `1` as a root of `P`
   is the sum of those of the `Q_k(X^f)`, and by `RankinSelberg.rootMultiplicity_one_comp_X_pow`
   each equals that of `1` in `Q_k`. That is `0` for `k ≠ 0` and at most `1` for `k = 0`, so
   `P.rootMultiplicity 1 ≤ 1`. Further `P(q_F) = ∏_k Q_k(q_F^f) = ∏_k Q_k(q_E) ≠ 0`.
5. **Conclusion.** `m d > 0`: `m > 0`, and `d = 0` would make `π₀` a representation of
   `GL_0(F)`, for which no L-polynomial exists. Statement 3 makes `π₀` supercuspidal, and
   `isSupercuspidal_realPowerTwist_determinantNorm_iff` transfers this to `π = |det|^{-t} ⊗ π₀`.

## Relation to the source

Henniart–Herb prove Proposition 5.5 (printed pp. 152–153) for a cuspidal `τ` with stabilizer
of order `d₁`. They write the lift as `I(π₁ × κπ₁ × ⋯ × κ^{e₁−1}π₁)` with `π₁` discrete
(Corollary 2 and the Lemma of 5.3), compare `L(π × π̌, s) = ∏_g L(τ × τ̌^g, s)` (Theorem 5.1(b)),
which has a pole of order `d₁` at `s = 0` and no other real pole (§2.5, Fact 1), with
`∏_{i,j} L(κ^{i+j}π₁ × π̌₁, s)` (§2.5, Fact 3), deduce that `π₁` is cuspidal (§2.5, Fact 2),
and conclude `e₁ = d₁`. For `d₁ = 1` this module follows the same L-function comparison but
replaces the Lemma of 5.3 by statement 3, which concludes supercuspidality directly from the
pole at `s = 0` being simple and the absence of a pole at `s = -1`; statement 3 itself rests on
the description of tempered representations as inductions of discrete series and on JPSS
(8.2) and (8.4). The twist to a square-integrable `τ₀` replaces the essentially discrete
setting of the source, since statement 1 and statement 2 are stated for square-integrable `τ`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Source ID `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page =
  printed page − 130). §2.5, printed p. 138; Theorem 5.1, printed p. 151; 5.3 and
  Proposition 5.5, printed pp. 151–153.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464. Source ID `jpss-1983-rankin-selberg`, SHA-256
  `d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245`. (8.1)–(8.4), printed
  pp. 443–452.
