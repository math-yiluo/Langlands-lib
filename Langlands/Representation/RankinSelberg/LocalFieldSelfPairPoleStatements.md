# Poles of Rankin–Selberg L-factors at `s = 0` and `s = -1`

The module `Langlands.Representation.RankinSelberg.LocalFieldSelfPairPoleStatements`, namespace
`Langlands.RankinSelberg`, states two propositions on the poles of local Rankin–Selberg
L-functions of pairs, after Jacquet, Piatetski-Shapiro and Shalika (JPSS 1983):

- `LocalFieldSupercuspidalPairPolesStatement.{u, uV, uW}`: for irreducible square-integrable
  supercuspidal `τ`, `τ'` of `GL_n(K)`, `L(s, τ × τ̌')` has no pole at `s = -1`, at most a
  simple pole at `s = 0`, and a pole at `s = 0` exactly when `τ ≅ τ'`.
- `LocalFieldTemperedSelfPairSupercuspidalityStatement.{u, uV}`: an irreducible tempered `π`
  of `GL_n(K)`, `n > 0`, such that `L(s, π × π̌)` has at most a simple pole at `s = 0` and no
  pole at `s = -1` is supercuspidal.

The module states the two propositions and does not prove them.

## Notation (Library)

- `K : Type u` is a nonarchimedean local field of characteristic zero given by instances
  `[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]`;
  `q = (LocalFieldData.ofInstances K).residueCardinality` is its residue cardinality.
- `AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π σ P` (module
  `Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData`), for a nontrivial
  unitary additive character `ψ` and an additive Haar measure `ν` of `K`: for positive ranks,
  `L(s, π × σ) = 1 / P(q^{-s})` in the sense of the JPSS zeta integrals
  (`IsPadicSymmetricLPolynomial`: `P` has constant term `1` and `1 / P(q^{-s})` generates the
  span of the zeta integrals); `False` at rank zero.
- `smoothContragredient ρ` (module `Langlands.Representation.Smooth.Contragredient.Definitions`):
  the smooth contragredient `ρ̌`.
- `GeneralLinear.IsSupercuspidal` (module `Langlands.Representation.Classification.Supercuspidal`):
  admissible with vanishing Jacquet coinvariants along every proper block parabolic subgroup and
  its conjugates. `JacquetLanglands.IsSquareIntegrable` (module
  `Langlands.JacquetLanglands.EssentiallySquareIntegrable`): admissible, with unitary central
  character and matrix coefficients square-integrable modulo the centre, for every Haar measure.
- `BaseChange.IsTemperedRep` (module `Langlands.BaseChange.PseudoCoefficient`): admissible, with
  unitary central character and matrix coefficients in `L^{2+ε}` modulo the centre for every
  `ε > 0`, for every Haar measure.

## Poles and roots

`L(s) = 1 / P(q^{-s})` has a pole at `s` exactly when `P(q^{-s}) = 0`. At `s = 0` the variable
is `X = 1`, and since `s ↦ q^{-s}` has nonzero derivative, the order of the pole at `s = 0` is
the multiplicity of `1` as a root of `P` (`P.rootMultiplicity 1`). At `s = -1` the variable is
`X = q`. So "at most a simple pole at `s = 0`" is `P.rootMultiplicity 1 ≤ 1`, "a pole at
`s = 0`" is `P.IsRoot 1`, and "no pole at `s = -1`" is `P.eval q ≠ 0`.

## `LocalFieldSupercuspidalPairPolesStatement`

For `n > 0`, irreducible `τ : Representation ℂ (GeneralLinear n K) V` and
`τ' : Representation ℂ (GeneralLinear n K) W` (`V : Type uV`, `W : Type uW`) that are both
supercuspidal and square-integrable, and every `ψ`, `ν` and `Q` with
`IsPadicRankLPolynomial ψ ν τ (smoothContragredient τ') Q`:

`Q.eval q ≠ 0`, `Q.rootMultiplicity 1 ≤ 1`, and `Q.IsRoot 1 ↔ Nonempty (τ.Equiv τ')`.

**Source.** JPSS 1983, Proposition (8.1)(ii) (printed p. 443): for an irreducible
supercuspidal `π` and an irreducible `σ` of Whittaker type of the same rank,
`L(s, π × σ) = ∏ (1 − a q^{-s})^{-1}`, the product over the complex numbers `a = q^{-u}` with
`π ⊗ α^{-u} ≃ σ̃`, where `α = |det|`. The printed condition reads `π ⊗ α^{-u} ≃ σ`; the
contragredient is missing, as explained in the section "Interpretation" of the Library page
`Langlands/Representation/RankinSelberg/TemperedLFactorStatement.md`. Henniart–Herb, §2.5,
Fact 1 (printed p. 138), also flag a misprint there and write the condition as
`π̌ ⊗ α^{-u} ≃ σ`, which for `σ = τ̌'` reads `τ ⊗ α^{u} ≃ τ'`. The derivation below gives the
same three conclusions with either condition, since it uses only `Re u = 0` or `Re u = ±1`.
Each `a` occurs once, so the denominator is `Q(X) = ∏_a (1 − aX)` with distinct `a`.

**Derivation.** Take `σ = τ̌'`, so `σ̃ ≅ τ'` (the contragredient of the contragredient of an
admissible representation). The roots of `Q` are the `a^{-1}`, each simple, which gives the
bound on the multiplicity of `1`.

- `Q(1) = 0` exactly when `a = 1` occurs, that is when `τ ⊗ α^{-u} ≅ τ'` for some `u` with
  `q^{-u} = 1`. Then `u ∈ (2πi / log q) ℤ` and `α^{-u}` is trivial, so this is `τ ≅ τ'`.
- `Q(q) = 0` would need `a = q^{-1}`, so `q^{-u} = q^{-1}` and `α^{-u} = α^{-1}`: then
  `τ ⊗ α^{-1} ≅ τ'`. On the central element `ϖ · 1` (`ϖ` a uniformizer) the central character
  of the left side is `ω_τ(ϖ) q^{n}`, of absolute value `q^n > 1`, while that of `τ'` has
  absolute value `1`, because `τ` and `τ'` have unitary central characters and `n > 0`. So
  `Q(q) ≠ 0`. (With the condition of Henniart–Herb one gets `τ ⊗ α ≅ τ'` instead, excluded
  in the same way by the absolute value `q^{-n} < 1`.)

Both `τ` and `τ'` are supercuspidal: the source needs `τ` supercuspidal and `σ` irreducible
of Whittaker type, and `τ̌'` is irreducible supercuspidal, hence generic.

## `LocalFieldTemperedSelfPairSupercuspidalityStatement`

For `n > 0` and an irreducible `π : Representation ℂ (GeneralLinear n K) V` (`V : Type uV`)
with `IsTemperedRep π`, and every `ψ`, `ν` and `P` with
`IsPadicRankLPolynomial ψ ν π (smoothContragredient π) P`, `P.rootMultiplicity 1 ≤ 1` and
`P.eval q ≠ 0`: `GeneralLinear.IsSupercuspidal π`.

**Sources.** The statement combines:

1. the description of irreducible tempered representations of `GL_n(K)` as normalized
   parabolic inductions `π ≅ Ind(δ_1 × ⋯ × δ_r)` of irreducible square-integrable `δ_i`
   (Kudla 1994, Proposition 2.2.1, printed p. 373; Rodier 1982, §4.3, Proposition 12,
   printed p. 212); JPSS take this form as their definition of tempered representations
   ((8.4), display (1), printed p. 451);
2. JPSS (8.4), Proposition (printed pp. 451–452): for such `π` and `σ = Ind(σ_1 × ⋯ × σ_t)`,
   `L(s, π × σ) = ∏_{i, j} L(s, δ_i × σ_j)`; with `π̌ ≅ Ind(δ̌_1 × ⋯ × δ̌_r)`;
3. the description of an irreducible square-integrable `δ` as the square-integrable component
   `σ(ρ_1, …, ρ_k)` of the induction of the segment `ρ_i = ρ ⊗ α^{(k+1)/2 − i}`, `ρ` irreducible
   supercuspidal (Zelevinsky 1980, Theorem 9.3, printed p. 198; JPSS (8.2), printed
   pp. 443–445), and JPSS (8.2), Theorem, display (5): applied to `δ` and `δ̌`,
   `L(s, δ × δ̌) = ∏_{j=0}^{k-1} L(s + j, ρ × ρ̌)`;
4. Proposition (8.1)(ii) for `ρ × ρ̌`, which has a pole at `s = 0`.

**Derivation.** By 1 and 2, `P = ∏_{i, j} P_{ij}` with `L(s, δ_i × δ̌_j) = 1 / P_{ij}(q^{-s})`.
Each diagonal factor `P_{ii}` has `1` as a root, since `L(s, δ_i × δ̌_i)` contains the factor
`L(s, ρ_i × ρ̌_i)` with a pole at `s = 0` (3 and 4). The multiplicities add up, so
`P.rootMultiplicity 1 ≥ r`, and the hypothesis gives `r = 1` (`r ≥ 1` as `n > 0`): `π = δ`
is square-integrable. If the segment of `δ` has length `k ≥ 2`, then `L(s, δ × δ̌)` contains
`L(s + 1, ρ × ρ̌)`, which has a pole at `s = -1`, so `P(q) = 0`, against the hypothesis. Hence
`k = 1`, and `π = ρ` is supercuspidal.

**Scope.** The statement uses the analytic temperedness `IsTemperedRep`; the description 1 of
such representations as inductions is a theorem used by the derivation, not a hypothesis. The
hypothesis on the pole at `s = 0` alone does not suffice: the Steinberg representation of
`GL_2(K)` is square-integrable, with `L(s, St × St) = ζ(s) ζ(s + 1)` (from 3, as
`St = σ(α^{1/2}, α^{-1/2})`), which has a simple pole at `s = 0` and a pole at `s = -1`.

## Sources

- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464. Source ID `jpss-1983-rankin-selberg`, SHA-256
  `d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245` (printed page = PDF
  page + 365; scan without text layer). (8.1), printed p. 443; (8.2), printed pp. 443–445;
  (8.4), printed pp. 451–452.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Source ID `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`. §2.5, Facts 1–3,
  printed p. 138, collect these JPSS results.
- S. S. Kudla, *The local Langlands correspondence: the non-archimedean case*, Motives, Part 2,
  Proc. Sympos. Pure Math. 55 (1994), 365–391. Source ID
  `kudla-1994-local-langlands-nonarchimedean`, SHA-256
  `0e1f9bc9986fc136081f0eed1aaafb50302acacb5a23e9538581f2f5b533198b`. Proposition 2.2.1,
  printed p. 373.
- F. Rodier, *Représentations de GL(n, k) où k est un corps p-adique*, Astérisque 92–93
  (1982), 201–218. Source ID `rodier-1982-gln`, SHA-256
  `389a9155f59022f5f5403bf568216f66b407b6d47e98221d115dcd85e076c8fc`. §4.3, Proposition 12,
  printed p. 212.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ÉNS (4) 13 (1980), 165–210. Source ID
  `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`. Theorem 9.3, printed
  p. 198.
