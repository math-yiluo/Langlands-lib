# Truncated Eisenstein families: joint measurability of the truncations

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyJointMeasurabilityStatement` states one
proposition, `Langlands.Global.LocalTruncatedEisensteinFamilyJointMeasurabilityStatement`. The
file states the proposition and does not prove it. It imports only
`Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsStatement` and uses only
definitions from the Library.

## The proposition

The proposition quantifies over every number field `F`, connected reductive `G`, maximal split
torus `i` and generic cocharacter `ν`. It then quantifies over **every** subgroup `K` of `G(𝔸)`
with

- `IsMaximalCompactSubgroup F G K`, and
- compatibility of `P_0(𝔸) ∩ K` with the positive torus of every Siegel setup
  (`AdelicSiegelFactors.IsPositiveTorusCompatible`),

and over all `D`, `hρ`, `hK₀`, `hK`. The Iwasawa decompositions `P_0(𝔸)K = G(𝔸)` and
`Q(𝔸)K = G(𝔸)` for standard `Q` enter through the hypotheses `hK₀` and `hK`. So `K` ranges over
the subgroups with the four conditions of
[`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`](AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement.md).

The remaining binders are those of the third conjunct of that proposition, copied word for word:

- a closed matrix realization `rho` with the smoothness data `hsmooth`, `hcalc`;
- a Haar measure `μ₁` on `G(𝔸)¹`;
- a standard parabolic `P = P_J` and square-integrable induced forms `v_1, …, v_q` (elements of
  Lapid's space `A²_P`, `IsSquareIntegrableInducedForm`);
- coefficients `b_l`, meromorphic on the whole parameter space with domain of holomorphy the
  whole space;
- a family `E` such that, for each `g`, `λ ↦ E(λ, g)` is meromorphic with domain of holomorphy
  `DE` (`IsMeromorphicInCoordinatesOn`; in particular `DE` is open and dense), and
  `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` for the parameters with `R < ⟨Re λ, α^∨⟩` for all
  `α ∈ Δ_0 ∖ J` and some `R` (`IsStandardRegularParameter D J.roots R`);
- coordinates `e : ℝⁿ ≃ 𝔞_P^*` and a compact set `C ⊆ ℝⁿ` with `i e(x) ∈ DE` for `x ∈ C`.

Let `μQ` be the measure on `G(F) \ G(𝔸)¹` induced by `μ₁`
(`LeftCosetSpace.discreteQuotientMeasure`). Let `ΛE T x q = Λ^T E(i e(x))(q.out)`: the
truncation `normOneTruncation` of `g ↦ E(i e(x), g)`, evaluated at the representative `q.out`
of the coset `q`. The conclusion is:

there is `c₀` such that for every `T ∈ V T` with `c₀ < β(T)` for all simple relative roots `β`,
the function `(x, q) ↦ ΛE T x q` on `ℝⁿ × G(F) \ G(𝔸)¹` is almost everywhere strongly
measurable (`AEStronglyMeasurable`) for the product measure `(volume.restrict C).prod μQ`.

The quotient `G(F) \ G(𝔸)¹` carries the Borel σ-algebra of its quotient topology, and
`ℝⁿ × G(F) \ G(𝔸)¹` the product σ-algebra.

### Relation to `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`

- The third conjunct of that proposition asserts, beyond a threshold `c₀`, two things: the
  `AEStronglyMeasurable` clause above, and square integrability of each `ΛE T x` with a bound
  on `∫ |ΛE T x|² dμQ` uniform in `x ∈ C`. This proposition is the first of the two alone; its
  conclusion is that clause word for word, and its binders and `let` definitions (`μQ`, `ΛE`)
  are those of the third conjunct word for word.
- That proposition asserts the existence of one subgroup `K` with the four conditions, quantified
  before `D`, `hρ`, `hK₀`, `hK`. This proposition is universal in `K` instead: it holds for
  every subgroup with `IsMaximalCompactSubgroup F G K` and the positive-torus compatibility,
  with the two Iwasawa decompositions as the hypotheses `hK₀`, `hK`. So an argument that
  produces some `K` with the four conditions, for other reasons, can apply this proposition to
  that `K` and to its own data without conversion.

## Sources

- J. Arthur, *A trace formula for reductive groups I: terms associated to classes in `G(ℚ)`*,
  Duke Math. J. 45 (1978), 911–952, registered as
  `arthur-1978-trace-formula-reductive-groups-I`: Lemma 5.1 (p. 936, PDF page 26). For a
  parabolic subgroup `P` there are `c` and `N` with
  `∑_{δ ∈ P(ℚ) \ G(ℚ)} τ̂_P(H(δx) − X) ≤ c (‖x‖ e^{‖X‖})^N` for all `x` and `X`; in particular
  the sum is finite. Arthur works over `ℚ`. For the Library's heights over a number field `F`
  and every compact `K` with `P_0(𝔸)K = G(𝔸)`, the finiteness of the sums over
  `δ ∈ P(F) \ G(F)` is the theorem `Langlands.Global.ArthurTruncation.truncationFiniteness`
  (proving `TruncationFinitenessStatement` of
  [`ArthurTruncationStatement`](ArthurTruncationStatement.md)).
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85): Lemma 1.4
  (p. 95). Its estimate is stated for a measure space `(S, dσ)` and a measurable function
  `σ ↦ φ(σ, ·)` from `S` to `C^r(G(ℚ) \ G(𝔸)¹ / K_0)`, and bounds integrals over `S` of
  `|Λ^T φ(σ, x)|`; it is applied to families of this kind.
- J. Arthur, *An introduction to the trace formula*, in: J. Arthur, D. Ellwood, R. Kottwitz
  (eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4
  (2005), registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. §6, p. 29
  (PDF page 41): the sum over `δ` in the truncated kernel (6.1) may be taken over a finite set
  for each `x`, by Lemma 5.1 of the 1978 paper. §13, p. 71 (PDF page 83): Proposition 13.2 (b),
  the same estimate as Lemma 1.4 of the 1980 paper for a measurable function
  `ω ↦ φ(ω, ·)` on a measure space `(Ω, dω)`, and the formula
  `Λ^T φ(ω, x) = ∑_P (−1)^{dim(A_P/A_G)} ∑_{δ ∈ P(ℚ) \ G(ℚ)} ∫_{N_P(ℚ) \ N_P(𝔸)} φ(ω, nδx) dn · τ̂_P(H_P(δx) − T)`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9),
  §2, pp. 311–312 (PDF pages 320–321). This is the setting of the proposition, over a number
  field. On p. 311 Lapid fixes a maximal compact subgroup `K` of `G(𝔸)` in good position with
  respect to the minimal Levi subgroup `M_0`, a minimal parabolic subgroup `P_0`, a Siegel
  domain `S` in `G(𝔸)` and a height `‖·‖`. He defines the space `A²_P` and the Eisenstein
  series `E_P(g, φ, λ) = ∑_{γ ∈ P \ G} φ_λ(γg)`, `φ_λ(g) = φ(g) e^{⟨λ, H_P(g)⟩}`, which
  converges for `Re λ` sufficiently regular in the positive Weyl chamber. On p. 312 he states
  the Working hypothesis: for `φ ∈ A²_P` and `λ_0 ∈ 𝔞^*_{P,ℂ}` there are an open
  neighbourhood `N` of `λ_0` and integers `n`, `m` such that
  `[∏_{α ∈ R(T_M, U)} ⟨λ − λ_0, α^∨⟩]^m E(·, φ, λ)` is a holomorphic function from `N` to the
  Fréchet space of smooth functions `f` on `G \ G(𝔸)` with finite norms
  `sup_{g ∈ S} |[R(X) f](g)| ‖g‖^{−n}`, `X ∈ U(𝔤_ℂ)`, with `S` the Siegel domain fixed on
  p. 311. The same page defines the truncation
  `Λ^T φ(g) = ∑_{P_0 ⊆ P} (−1)^{dim 𝔞_P^G} ∑_{γ ∈ P \ G} φ_P(γg) τ̂_P(H_P(γg) − T)` of left
  `G(F)`-invariant, locally bounded, measurable functions `φ`. The derivation below does not
  use the Working hypothesis. The hypothesis concerns the one fixed `K` in good position with
  respect to `M_0`, whereas the proposition admits every `K` with the four conditions above.
  The four conditions do not include good position with respect to `M_0`.
- J. Lebl, *Tasty Bits of Several Complex Variables*, version 4.4 (2026), registered as
  `lebl-tasty-bits-several-complex-variables-v4.4` (PDF page = printed page). Theorem 1.2.1
  (p. 20): a function continuous on a closed polydisc `Δ̄_ρ(a)` and holomorphic in `Δ_ρ(a)` is
  equal on `Δ_ρ(a)` to a power series `∑_α c_α (z − a)^α` converging uniformly absolutely on
  compact subsets; conversely such a series defines a holomorphic function. Proposition 1.2.2
  (p. 22): `c_α = ∂^α f(a) / α!`, and the Cauchy estimates `|c_α| ≤ ‖f‖_Γ / ρ^α`, `Γ` the
  distinguished boundary. Proposition 1.2.3 (p. 23): a locally uniform limit of holomorphic
  functions is holomorphic, and its derivatives are the limits of the derivatives. Theorem 1.6.1
  (p. 40, Riemann extension theorem): if `U` is a domain, `d` is holomorphic on `U` and not
  identically zero, and `u` is holomorphic on `U \ d⁻¹(0)` and locally bounded in `U`, then `u`
  extends uniquely to a holomorphic function on `U`. Exercise 1.6.5 (p. 43): the complement of
  the zero set of a holomorphic function in a domain is connected.

## Derivation

The proposition is derived from these sources and from theorems of the Library. None of the
sources states it in this form. Arthur's estimates take the measurability of the family as a
hypothesis, and Lapid's Working hypothesis concerns a fixed `K` in good position. The
proposition, by contrast, asserts measurability of the truncations along imaginary parameters
for every `K` with the four conditions. The theorem
`Langlands.Global.ArthurTruncation.aestronglyMeasurable_normOneTruncation_imaginary_family`
of [`ArthurTruncationFamilyMeasurability`](ArthurTruncationFamilyMeasurability.md) reduces
the conclusion to two properties of the group slices `g ↦ E(i e(x), g)` for `x ∈ C`: Borel
measurability on `G(𝔸)¹`, and invariance under left multiplication by rational norm-one
elements. Steps 1–4 derive these properties from the hypotheses of the proposition. They use
`K` only through `hK J`, the decomposition `P(𝔸)K = G(𝔸)` that defines the Eisenstein series.
Step 5 concludes.

Fix the data, a real number `R` as in the hypothesis on `E`, and a complex linear isomorphism
`ε : ℂ^m ≃ 𝔞^*_{P,ℂ}`. The meromorphy hypotheses hold in every linear chart, so parameters are
identified with their coordinates. Polydiscs are `Δ_ρ(a) = {z : |z_i − a_i| < ρ_i for all i}`.
For `g ∈ G(𝔸)` write `f_g(λ) = E(λ, g)`. Write `Reg_R` for the set of parameters with
`IsStandardRegularParameter D J.roots R`, that is, with `R < ⟨Re λ, α^∨⟩` for all
`α ∈ Δ_0 ∖ J`.

1. *The regular region.* `Reg_R` is open and nonempty, by
   `Langlands.Global.ArthurTruncation.standardRegularRegion`. It applies to `J.roots ⊆ Δ_0`
   together with a retraction `π` of the standard parabolic subgroup onto its Levi subgroup.
   The retraction is `Langlands.GroupScheme.leviRetraction`, with `levi ≫ π = 𝟙` by
   `Langlands.GroupScheme.levi_comp_leviRetraction`. Both inputs of the retraction come from
   `Langlands.GroupScheme.Standard.parabolicStructure`: the multiplication isomorphism
   `L × U → P` is its fourth part, and the normality of the unipotent subgroup `U` is a clause
   of its third part, `LeviSubgroup.IsGeometricUnipotentRadical`. By the meromorphy
   hypothesis on `E` (the first two clauses of `IsMeromorphicOn`), `DE` is open and dense. So
   `O = Reg_R ∩ DE` is a nonempty open set, and it does not depend on `g`.
2. *Borel slices at regular parameters.* For `λ ∈ Reg_R` and every `g`, the hypothesis gives
   `E(λ, g) = ∑_l b_l(λ) E_P(v_l, λ)(g)`, with `E_P(v_l, λ)` the series
   `IsIwasawaCompact.eisensteinSeries` of `hK J`. This series is the unconditional sum,
   over the set `P(F) \ G(F)`, of the functions `g ↦ v_l(γg) m_P(γg)^λ`. That set is
   countable: `G(F)` is a discrete subgroup of the second countable group `G(𝔸)`
   (`LeftCosetSpace.countable_of_isDiscrete`, `AdelicGroupPoints.isDiscrete_rationalSubgroup`).
   Each term is continuous in `g`. Indeed, `v_l` is continuous (the first clause of
   `IsAdelicSmoothFunction` inside `IsAutomorphicFunctionOn`, inside
   `IsSquareIntegrableInducedForm`), and
   `g ↦ m_P(g)^λ` is continuous for every `K` with `P(𝔸)K = G(𝔸)`
   (`IsIwasawaCompact.continuous_heightPower`). In `ℂ` a family is summable exactly when it
   is absolutely summable (Mathlib's `summable_norm_iff`). So the set of `g` where the terms
   are summable is Borel; on it the sum is the limit of the partial sums along an enumeration;
   elsewhere it is `0`. Hence `g ↦ E(λ, g)` is Borel on `G(𝔸)` for every `λ ∈ Reg_R`. No
   convergence of the series is used.
3. *Rational invariance on `DE`.* For every `λ`, each series `E_P(v_l, λ)` is left
   `G(F)`-invariant, by `Langlands.Global.eisensteinSeries_leftRationalInvariant`. This holds
   for every `K` with `P(𝔸)K = G(𝔸)` and also in the nonsummable case. Its hypotheses are
   satisfied: `v_l` is left invariant under the subgroup `parabolicQuotientSubgroup` (the
   first clause of `IsAutomorphicFunctionOn`); the Levi subgroup is rational
   (`IsRationalLeviSubgroup`) and the unipotent subgroup is the geometric unipotent radical
   (`LeviSubgroup.IsGeometricUnipotentRadical`), by `Standard.parabolicStructure`. So, for
   `γ ∈ G(F)` and `g ∈ G(𝔸)`, the functions `f_{γg}` and `f_g` agree on `Reg_R`. Both are
   meromorphic with domain of holomorphy `DE`. By
   `Langlands.Analysis.Meromorphic.IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open`, applied in
   the chart `ε` to the nonempty open set `ε⁻¹(Reg_R)` (step 1), they agree on `DE`:
   `E(λ, γg) = E(λ, g)` for `λ ∈ DE`. This holds in particular for `λ = i e(x)` with `x ∈ C`
   and for rational norm-one elements `γ`.
4. *Borel slices on `DE`.* Fix `λ_0 ∈ DE`; we show that `g ↦ E(λ_0, g)` is Borel on `G(𝔸)`.
   The point `λ_0` may lie in a connected component of `DE` other than those meeting `O`. So
   the values at `λ_0` are reached by analytic continuation along countably many chains of
   polydiscs. The chains may pass through points outside `DE` at which `f_g` extends
   holomorphically.
   1. *Derivatives on `O`.* For `a ∈ O` and every multi-index `α`, the map
      `g ↦ ∂^α f_g(a)` is Borel. The proof is by induction on `|α|`, simultaneously for all
      `a ∈ O`. For `α = 0` this is step 2, since `O ⊆ Reg_R`. The induction step is
      `∂_j ∂^α f_g(a) = lim_k k (∂^α f_g(a + e_j / k) − ∂^α f_g(a))`. Here `f_g` is
      holomorphic on the open set `O ⊆ DE`, which contains `a + e_j / k` for all large `k`,
      independently of `g`. Pointwise limits of Borel functions are Borel.
   2. *Chains and their values.* A *chain* is a finite sequence `(a_1, ρ_1), …, (a_k, ρ_k)`
      with centres `a_j ∈ (ℚ + iℚ)^m` and polyradii `ρ_j ∈ ℚ_{>0}^m`. Write
      `Δ_j = Δ_{ρ_j}(a_j)`. A chain satisfies `a_1 ∈ O`, `a_{j+1} ∈ Δ_j` and `λ_0 ∈ Δ_k`.
      There are countably many chains. For a chain and `g`, define coefficients recursively:
      `c^{(1)}_α(g) = ∂^α f_g(a_1) / α!`, and
      `c^{(j+1)}_β(g) = ∑_{α ≥ β} binom(α, β) c^{(j)}_α(g) (a_{j+1} − a_j)^{α−β}` where this
      series converges absolutely, and `0` elsewhere. The chain is *admissible at `g`* if
      `∑_α |c^{(j)}_α(g)| ρ_j^α < ∞` for every `j`. Its *value* is
      `V(g) = ∑_α c^{(k)}_α(g) (λ_0 − a_k)^α`. By step 4.1, every `c^{(j)}_α` is a Borel
      function of `g`, being built from Borel functions by countable sums on Borel sets of
      absolute convergence. So the set `A` of `g` at which the chain is admissible is Borel,
      and `V` is Borel on `A`.
   3. *Admissible chains compute `E(λ_0, g)`.* Let the chain be admissible at `g`. Put
      `P_j(z) = ∑_α c^{(j)}_α(g) (z − a_j)^α`. By admissibility this series converges uniformly
      absolutely on `Δ_j`, so `P_j` is holomorphic there (Lebl, Theorem 1.2.1). We show
      `P_j = f_g` on `Δ_j ∩ DE` by induction on `j`.
      - For `j = 1`: on a small polydisc around `a_1` inside `DE`, `f_g` equals its Taylor
        series `P_1` (Theorem 1.2.1 and Proposition 1.2.2).
      - From `j` to `j + 1`: the partial sums of `P_j` converge to `P_j` uniformly on
        `Δ_j`, so `P_j` may be differentiated termwise (Proposition 1.2.3). The termwise
        differentiated series converge absolutely at `a_{j+1}`, because
        `|a_{j+1,i} − a_{j,i}| < ρ_{j,i}` for every `i`. So the Taylor coefficients
        `∂^β P_j(a_{j+1}) / β!` of `P_j` at `a_{j+1} ∈ Δ_j` are the `c^{(j+1)}_β(g)`. By
        Theorem 1.2.1 and Proposition 1.2.2, applied to a closed polydisc around `a_{j+1}`
        inside `Δ_j`, `P_{j+1} = P_j` on the corresponding open polydisc. Hence
        `P_{j+1} = f_g` on its intersection with `DE`.
      - In both cases, the local agreement extends to `Δ_j ∩ DE`, for the index `j` being
        treated, by the uniqueness of meromorphic continuation,
        `Langlands.Analysis.Meromorphic.eq_of_hasLocalDenominators`. It is applied on the
        connected open set `Ω = Δ_j`, at `t₀ = a_j`, with `Φ₁ = P_j`, holomorphic on
        `D₁ = Δ_j` with denominator `1`. The second function is `Φ₂ = f_g` on `D₂ = DE`,
        which is dense; it has local scalar denominators at every point by the meromorphy
        hypothesis, as in `Langlands.Analysis.Meromorphic.IsMeromorphicOn.flat`.

      Since `λ_0 ∈ Δ_k ∩ DE`, `V(g) = P_k(λ_0) = E(λ_0, g)`.
   4. *Every `g` has an admissible chain.* Let `D_g` be the set of points `z` with an open
      neighbourhood `U` and a holomorphic `H` on `U` such that `H = f_g` on `U ∩ DE`. It is
      open and contains `DE`. Since `DE` is dense, such local extensions are unique, and they
      glue to a holomorphic `F_g` on `D_g` with `F_g = f_g` on `DE`.
      - *`D_g` is connected.* At each point `z`, the meromorphy hypothesis gives a connected
        open `W ∋ z` and holomorphic functions `d`, `h` on `W` with `d` not identically
        zero and `d f_g = h` on `DE ∩ W`. Then `h / d` is holomorphic on `W ∖ d⁻¹(0)`, so
        `W ∖ d⁻¹(0) ⊆ D_g`. Suppose `D_g` is the union of disjoint open sets `A₁` and `A₂`.
        The indicator function `u` of `A₁` is holomorphic and bounded on `D_g`. On each such
        `W`, the Riemann extension theorem (Lebl, Theorem 1.6.1), applied to `u` on
        `W ∖ d⁻¹(0)`, extends `u` holomorphically to `W`. The extension agrees with `u` on
        `W ∩ D_g`: both are continuous there and agree on `W ∖ d⁻¹(0)`, which is dense in `W`
        because `d⁻¹(0)` has empty interior by the identity theorem. These extensions glue
        to a continuous function on `ℂ^m`. It takes values in `{0, 1}` on the dense set
        `D_g`, hence everywhere, so it is constant on the connected space `ℂ^m`. So `A₁` or
        `A₂` is empty. (For a single zero set this is Lebl, Exercise 1.6.5.)
      - *Chains in `D_g` reach `λ_0`.* Let `Y` be the set of `z ∈ D_g` that lie in the last
        polydisc of a sequence as in step 4.2 (without the condition on `λ_0`) all of whose
        closed polydiscs `Δ̄_j` lie in `D_g`. `Y` is open. It is nonempty because the open
        set `O ⊆ D_g` contains a point `a_1` with coordinates in `ℚ + iℚ` together with a
        closed polydisc `Δ̄_{ρ_1}(a_1)` of rational polyradius. `Y` is also closed in `D_g`. Take
        `z ∈ D_g` in the closure of `Y`, and choose a rational polyradius `ρ` with
        `Δ̄_{3ρ}(z) ⊆ D_g`. Some point of `Y` lies in `Δ_ρ(z)`; let `Δ_k` be the last
        polydisc of a sequence containing it. Choose a point `a` of `Δ_k ∩ Δ_ρ(z)` with
        coordinates in `ℚ + iℚ`, and append `(a, 2ρ)`: then `Δ̄_{2ρ}(a) ⊆ Δ̄_{3ρ}(z) ⊆ D_g`
        and `z ∈ Δ_{2ρ}(a)`. Since `D_g` is connected, `Y = D_g ∋ λ_0`. This gives a chain
        whose closed polydiscs lie in `D_g`.
      - *Such a chain is admissible at `g`.* By induction, `c^{(j)}(g)` are the Taylor
        coefficients of `F_g` at `a_j`. This holds at `a_1 ∈ DE`, where `F_g = f_g` near
        `a_1`, and it passes from `a_j` to `a_{j+1}` as in step 4.3, because `F_g` agrees
        on `Δ_j` with its Taylor series at `a_j`. That agreement holds because `Δ̄_j` is a
        compact subset of `D_g`. So `F_g` is continuous on a closed polydisc
        `Δ̄_{ρ'}(a_j) ⊆ D_g` with `ρ' > ρ_j` componentwise, and it is holomorphic inside.
        Theorem 1.2.1 then gives the agreement. Let `M` be the maximum of `|F_g|` on the
        compact set `Δ̄_{ρ'}(a_j)`. The Cauchy estimates `|c^{(j)}_α(g)| ≤ M ρ'^{−α}`
        (Proposition 1.2.2) give
        `∑_α |c^{(j)}_α(g)| ρ_j^α ≤ M ∏_i (1 − ρ_{j,i} / ρ'_i)^{−1} < ∞`.
   5. *Conclusion of step 4.* Enumerate the chains as `c_1, c_2, …`, with admissibility sets
      `A_n` and values `V_n`. By step 4.4 the sets `B_n = A_n ∖ (A_1 ∪ … ∪ A_{n−1})`
      partition `G(𝔸)`, and by step 4.3 `E(λ_0, ·) = ∑_n 1_{B_n} V_n`. This is a Borel
      function on `G(𝔸)`, and so is its restriction to `G(𝔸)¹` along the continuous
      inclusion.
5. *Truncation, descent and conclusion.* Fix any `T`. The theorem
   `aestronglyMeasurable_normOneTruncation_imaginary_family` (statement
   `NormOneTruncationImaginaryFamilyMeasurabilityStatement`) applies with the genericity of
   `ν`, the data `D`, `hK₀` and `hρ` of the proposition, the compact set `C` and the Haar
   measure `μ₁`. Its other inputs are:
   - the meromorphy hypothesis on `E`;
   - `i e(x) ∈ DE` for `x ∈ C`;
   - step 4 at `λ_0 = i e(x)`, for the Borel group slices on `G(𝔸)¹`;
   - step 3, for the rational invariance.

   Its conclusion is the `AEStronglyMeasurable` clause of the proposition for this `T`, for the
   same function `(x, q) ↦ ΛE T x q` and the same measure `(volume.restrict C).prod μQ`. Its
   proof follows Arthur's formula for `Λ^T` (Arthur 2005, §13; Lapid 2011, p. 312). Continuity
   in `x` comes from holomorphy on `DE`. The constant terms are measurable as parametric
   integrals against the normalized measure on `N_Q(F) \ N_Q(𝔸)`. The cutoffs
   `τ̂_Q(H_Q(δg) − T)` are indicator functions of Borel sets. The sums over the countable sets
   `Q(F) \ G(F)` are countable sums of measurable functions, hence measurable. A measurable
   section of the quotient map `G(𝔸)¹ → G(F) \ G(𝔸)¹` gives the descent. The measurability
   argument does not need the finiteness of these sums. They are nevertheless finite at each
   point, so that `normOneTruncation` is Arthur's finite sum: for number fields `F` and every
   compact `K` with `P_0(𝔸)K = G(𝔸)`, this is
   `Langlands.Global.ArthurTruncation.truncationFiniteness`, the form over `F` of Arthur's
   Lemma 5.1 (1978) over `ℚ`.

The argument works for every `T`, so the threshold `c₀` plays no role in it (any `c₀`, for
instance `0`, will do). It appears so that the conclusion is the clause of the third conjunct
of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` word for word.
