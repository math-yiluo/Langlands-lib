# The constant term of a continued Eisenstein series on the imaginary axis

Module `Langlands.Global.AdelicEisensteinImaginaryConstantTermProof` proves
`Langlands.Global.EisensteinImaginaryConstantTermStatement` (module
`Langlands.Global.AdelicEisensteinWeakBruhatReduction`) as the theorem
`Langlands.Global.eisensteinImaginaryConstantTerm`. The proof is unconditional: it uses only
theorems proved in the Library.

## The statement

Let `fam` be a standard parabolic family of `G` over a number field `F`, let `I` and `J` be
standard indices, `K` a maximal compact subgroup of `G(𝔸)` in Iwasawa position for `P_I` whose
Levi restrictions are maximal compact, `rho` a closed matrix embedding of `G` into `GL_N`, and
`φ` a square-integrable induced form on `U_I(𝔸) M_I(F) \ G(𝔸)`. Let `E` be a function on
`𝔞_{P_I,ℂ}^* = ComplexCharacterParameter F (fam.P I)` with values in the functions on `G(𝔸)`
such that

* for every `g`, `λ ↦ E(λ)(g)` is meromorphic in linear coordinates with one domain of
  holomorphy `D_E` (`IsMeromorphicInCoordinatesOn`),
* `D_E` contains the imaginary axis `i 𝔞_{P_I}^*` (the range of `imaginaryParameter`), and
* `E(λ)` is the Eisenstein series `E(φ, λ)` (`IsIwasawaCompact.eisensteinSeries`) for all
  sufficiently regular `λ`.

The conclusion is a set `D` containing the imaginary axis such that, for every `g`,
`λ ↦ E(λ)_{P_J}(g)` (`StandardParabolicFamily.constantTerm`) is meromorphic in linear
coordinates with domain of holomorphy `D`, and such that at every imaginary parameter `λ` the
constant term `E(λ)_{P_J}` is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)`
(`StandardParabolicFamily.IsAutomorphicOn` at `J`) for `K_∞ = K ∩ G(𝔸_∞)` and `rho`. The proof
takes `D = D_E`.

Because the constant term integrates `E(λ)` over `U_J(F) \ U_J(𝔸)`, pointwise meromorphy of
`E` in `λ` alone does not control it. The proof therefore compares `E` with the meromorphic
continuation of Eisenstein series with values in the Fréchet spaces `𝔉^R_L` of right
`L`-invariant functions of uniform moderate growth, on which the constant term at a point is a
continuous linear form.

## The case `N = 0`

A closed subgroup of `GL_0` has a single adelic point
(`subsingleton_adelicGroupPoints_of_rank_zero`). Then every constant term is the function itself
(`ConstantTermDecay.constantTerm_eq_of_subsingleton`), so the meromorphy of
`λ ↦ E(λ)_{P_J}(g)` with domain `D_E` is the hypothesis on `E`. Automorphy follows from
`isAutomorphicFunctionOn_of_subsingleton`: left invariance is automatic, and the moderate growth
bound holds with constant `‖E(λ)_{P_J}(1)‖ + 1` and exponent `0`.

## The meromorphic continuation in Fréchet spaces

For `N > 0` the proof uses `EisensteinMeromorphicContinuationStatement` (Bernstein–Lapid 2024,
Theorem 2.3 (1), number field case, in the Fréchet formulation of their Corollary 8.6). The
Library proves it as
`eisensteinMeromorphicContinuation_of_induced_of_continuousCuspidalProjection
inducedHarishChandraEquations continuousCuspidalProjectionExistence`. Its structural hypotheses
come from the family: `G` is connected reductive (`fam.connectedReductive`) and `U_I` is the
geometric unipotent radical of `P_I` (`fam.isUnipotentRadical I`). The automorphy of `φ` on
`U_I(𝔸) M_I(F) \ G(𝔸)` is the first component of the hypothesis that `φ` is a
square-integrable induced form.

## Meromorphy of the constant term

Fix the linear chart `e₀ : ℂᵐ ≃ 𝔞_{P_I,ℂ}^*` given by a basis, and consider the family of scalar
functions `φ_g(s) = E(e₀ s)_{P_J}(g)`, indexed by `g ∈ G(𝔸)`. Write `j : U_J → G` for the
inclusion of the unipotent radical of `P_J`. The quotient `U_J(F) \ U_J(𝔸)` is compact
(`StandardParabolicFamily.compactSpace_radicalRationalQuotient`). So for every growth exponent
`R`, open subgroup `L` of `G(𝔸_f)` and point `g`, the constant term along `j` at `g` is a
continuous linear form on `𝔉^R_L` (`subgroupConstantTermEvalCLM`, whose value is given by
`subgroupConstantTermEvalCLM_apply`).

1. *Local meromorphic data.* At every point `s₀ ∈ ℂᵐ`,
   `exists_local_frechet_open_of_eisensteinContinuation` provides an open neighbourhood `W`, a
   space `𝔉^R_L` with `L` open, and a meromorphic function `f : W → 𝔉^R_L` with domain of
   holomorphy `D_f` whose underlying function at every `t ∈ D_f` is `E(e₀ t)`. Evaluating `f`
   at the constant-term forms gives `φ_g` on `D_f`, so
   `hasLocalMeromorphicData_of_isMeromorphicOn` gives local meromorphic data
   (`HasLocalMeromorphicData`) of the whole family `(φ_g)_g` at `s₀`.
2. *Gluing.* `exists_isMeromorphicOn_of_local` glues these into one set `U₀` such that every
   `φ_g` is meromorphic on `ℂᵐ` with domain of holomorphy `U₀`.
3. *Holomorphy on `e₀⁻¹ D_E`.* At every `s₀ ∈ e₀⁻¹ D_E`, `eisensteinWeaklyHolomorphicGrowthLift`
   provides an open neighbourhood `V ⊆ e₀⁻¹ D_E` and a map `v : V → 𝔉^R_L` such that every
   continuous linear form of `v` is holomorphic on `V` and the underlying function of `v(s)` is
   `E(e₀ s)`. Applied to the constant-term form at `g`, this shows that `φ_g` is holomorphic near
   `s₀`. Hence every `φ_g` is holomorphic on `e₀⁻¹ D_E`, which is open and dense by the
   hypothesis on `E` (at the point `g = 1`).
4. *Changing the domain of holomorphy.* `IsMeromorphicOn.congr_mono` restricts the domain of
   holomorphy of `φ_g` from `U₀` to the open dense set `U₀ ∩ e₀⁻¹ D_E`. Then
   `IsMeromorphicOn.of_extension` enlarges it to the open set `e₀⁻¹ D_E`, on which `φ_g` is
   holomorphic by step 3.
5. *All charts.* `isMeromorphicInCoordinatesOn_of_coordinates` turns meromorphy in the chart
   `e₀` with domain `e₀⁻¹ D_E` into meromorphy in every linear chart with domain `D_E`.

## Automorphy at imaginary parameters

Let `λ` be an imaginary parameter. Then `λ ∈ D_E` by hypothesis, and
`eisensteinHolomorphyAutomorphy` shows that `E(λ)` is an automorphic form on `G(F) \ G(𝔸)` for
`K_∞` and `rho`. `StandardParabolicFamily.isAutomorphicOn_top_iff` identifies this with
automorphy on the quotient attached to the full standard index `fam.top`. Since `J ≤ fam.top`
(`fam.le_top J`), `constantTermAutomorphy` (Mœglin–Waldspurger I.2.6 and I.2.17) shows that the
constant term `E(λ)_{P_J}` is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)`.

The holomorphy of `E` on the imaginary axis is a hypothesis of the statement (the axis lies in
`D_E`), so the proof does not use the holomorphy of the continued Eisenstein series on the
imaginary axis (Lapid 2011, Proposition 6).

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), Theorem 2.3 and Corollary 8.6.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995), I.2.6
  and I.2.17.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), Proposition 6.
