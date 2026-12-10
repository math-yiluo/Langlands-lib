# Detection by the constant term along `P` for torus Eisenstein series on coverings

The module `Langlands.Covering.CentralCoverTorusConstantTermDetection` defines the constant
term along the unipotent radical of a parabolic subgroup on a finite central covering
(`coverParabolicConstantTerm`) and states `CoverTorusConstantTermDetectionStatement`. The
statement is not proved in the module.

## The constant term along `P`

`coverParabolicConstantTerm iU hU jU f` is, for a parabolic subgroup `p : P → G` with
unipotent radical `iU : U → P` and a lift `ι_U` (`jU`) of the image of `U(𝔸)` in `G(𝔸)` to
the covering `E`, the function

\[
  f_P(x) = \int_{U(F)\backslash U(\mathbb A)} f(\iota_U(u)\,x)\,du ,
\]

with the Haar measure normalized by `vol(U(F) \ U(𝔸)) = 1`. It is the Library's
`coverSubgroupConstantTerm` along `iU ≫ p`, with `ι_U` restricted to the adelic points of the
image of `iU ≫ p` (the same restriction that `intertwiningOperator` makes for the target
radical). The hypothesis `hU : LeviSubgroup.IsGeometricUnipotentRadical iU` supplies the closed
immersion `iU ≫ p` and the affineness of `U` that this constant term requires.
`UniformGrowthFrechetSpace.constantTermEvaluation` (module
`Langlands.Covering.CentralCoverConstantTermEvaluation`) is the same constant term evaluated at a
point, as a continuous linear form on the spaces of uniform moderate growth.

## The statement

`CoverTorusConstantTermDetectionStatement.{u, v}` takes the data of
`CoverTorusConstantTermCriterionStatement` (module
`Langlands.Covering.CentralCoverTorusIntertwiningSingularities`), in the same order, up to the
compact-finite section:

- a number field `F`, a connected reductive group `G`, a parabolic subgroup `p : P → G` with
  split torus Levi subgroup `l : M → P`, split component `a : A → M`, root presentation `r` and
  unipotent radical `iU` (`LeviSubgroup.IsGeometricUnipotentRadical iU`);
- a finite central covering `π : E → G(𝔸_F)` (`IsFiniteCentralCovering`) with a lift `σ` of
  `G(F)` (`IsRationalLift`) and a lift `ι_U` of the image of `U(𝔸)` (`IsUnipotentLift`);
- a maximal compact subgroup `K` with `G(𝔸) = P(𝔸) K` (`IsIwasawaCompact p K`,
  `IsMaximalCompactSubgroup`), a closed matrix embedding `rho` of positive size and the
  archimedean calculus data `hsmooth`, `hcalc`;
- a split torus inducing character `χ` on `H ≤ E` (`IsCoverTorusInducingCharacter`) and a
  compact-finite section `φ ∈ coverCompactFiniteTorusSections …` for `χ`.

Let `X = X^*(P) ⊗ ℂ` (`ComplexCharacterParameter F P`) and let `Ec : X → (E → ℂ)` be a
continuation of the Eisenstein series of `φ` with domain of holomorphy `Dc`
(`IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT) (eisensteinSeries hK π σ φ) Ec
Dc`: for every `x ∈ E`, `λ ↦ Ec(λ)(x)` is meromorphic in linear coordinates with domain of
holomorphy `Dc`, and `Ec` agrees with the series for sufficiently regular `λ`). Let
`e : ℂⁿ ≃ X` be linear coordinates, `W ⊆ ℂⁿ` open, `q` holomorphic on `W`, and
`Gr : ℂⁿ → (E → ℂ)` with `s ↦ Gr(s)(x)` holomorphic on `W` for every `x`, such that

\[
  q(s)\,E_c(e(s))(x) = G_r(s)(x) \qquad (s \in W,\ e(s) \in D_c,\ x \in E).
\]

So `Gr` is a local regularization of the continued series: the product of the continuation
with the scalar `q ∘ e⁻¹` extends holomorphically to `e(W)`. The statement asserts: for every
`s ∈ W`, every direction `v ∈ ℂⁿ`, every `m` and all coefficients `b_0, …, b_{m-1}`, if the
constant term along `P` of

\[
  f = \sum_{i < m} b_i\, \partial_v^{\,i} G_r(s)
\]

vanishes, then `f = 0`. Here `∂_v^i Gr(s)` is `lineJet Gr s v i` (module
`Langlands.Analysis.Meromorphic.LineJetDivision`), the function
`x ↦ dⁱ/dtⁱ Gr(s + t v)(x)` at `t = 0`.

The statement holds for every continuation `Ec`: the values of `Ec` on `Dc` are those of the
unique meromorphic continuation, and those of `Gr` on `W` are then determined by continuity.

## Mathematical origin

C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (Cambridge
Tracts in Mathematics 113, 1995), work with a finite central covering of `G(𝔸)` in which `G(F)`
and the adelic unipotent radicals lift (I.1.1, printed p.2; I.1.3, printed pp.3–4). The
statement combines the following results, in the case of a minimal parabolic subgroup `P` whose
Levi subgroup `M` is a split torus.

- **I.3.4, Proposition (printed p.45).** A measurable function of moderate growth on
  `G(F) \ G(𝔸)` whose cuspidal components along all standard parabolic subgroups, `G`
  included, vanish is zero almost everywhere. The cuspidal component along `P'` is the pairing
  of the constant term along `P'` with the functions `g ↦ b(m_{P'}(g)) φ₀(g)`, `φ₀` a cuspidal
  automorphic form on `U'(𝔸)M'(F) \ G` and `b` smooth with compact support.
- **II.1.7, Proposition (printed p.92).** In the domain of convergence, the constant term of
  the Eisenstein series along a standard parabolic subgroup `P'` is the sum over `W(M, M')` of
  Eisenstein series of `M'` induced from the intertwined sections; for `M'` conjugate to `M`
  (here `P' = P`) it is the sum of the intertwining operators (part (i)).
- **IV.1.9, Proposition (printed p.140).** Where the continued series is holomorphic its values
  are automorphic forms ((b)(i)) with zero cuspidal projection if `M ≠ G` ((b)(ii)), and its
  constant terms are given by II.1.7, continued meromorphically ((c)(iii)). By (d), the same
  holds for `π ↦ Δ(d(π) E(φ, π))` whenever `d` is holomorphic on an open set `V` on which
  `d E` is holomorphic and `Δ` is a holomorphic differential operator on `V`.

With `d = q ∘ e⁻¹` and the constant-coefficient operator `Δ = ∑ b_i ∂_v^i`, the function `f` of
the statement is `Δ(d E)` at `e(s)`. By IV.1.9 (d) with (b)(i) it is an automorphic form, so it
is continuous and of moderate growth. Its cuspidal component along `G` vanishes by (b)(ii) when
`P ≠ G`. For a standard parabolic subgroup `P'` with `P ⊊ P' ⊊ G`, the Levi subgroup `M'` is not
conjugate to the torus `M`, and by (c)(iii) and (d) the constant term of `f` along `P'` is `Δ`
applied to `d` times the sum of II.1.7 (ii) of Eisenstein series of `M'` induced from its Borel
subgroup `M' ∩ P`; these have zero cuspidal components along `M'` by IV.1.9 (b)(ii) and (d) for
`M'`. The page of `Langlands.Covering.CentralCoverTorusIntertwiningSingularities` (section "The
constant-term criterion", Step 2 of "The argument") carries this out, including the
normalizations, the central twists on `M'` and the change from `K` to a maximal compact subgroup
satisfying I.1.4 (ii). The cuspidal component along `P` vanishes when the constant term of `f`
along `P` vanishes. I.3.4 then gives `f = 0` almost everywhere, hence everywhere by continuity.
If `M = G`, the radical `U` is trivial and the constant term along `P` is `f` itself.

The Library contains the covering form of I.3.4: `coverAutomorphicCuspidalVanishing` (module
`Langlands.Covering.CentralCoverAutomorphicCuspidalVanishing`) proves that an automorphic
function on the covering whose standard constant terms all lie in the Levi cuspidal annihilators
(`InCoverCuspidalAnnihilator`) is zero, for a standard parabolic family and a compact subgroup in
Iwasawa position for all its members.

## Form of the statement

The statement is the form in which the cuspidal components enter the proof of the constant-term
criterion (`coverTorusConstantTermCriterionReduction`, module
`Langlands.Covering.CentralCoverTorusConstantTermCriterionReduction`): there it is applied to the
numerator of a local Fréchet representative of the continued series, and it lets the division
theorem `exists_lineJet_division` transfer the divisibility of the constant term along `P` to the
series itself. It is the analogue, for split torus data on a finite central covering, of
`Langlands.KazhdanPatterson.KPEisensteinConstantTermDetectionStatement` for the
Kazhdan–Patterson covering. It is stated for every finite central covering, every compact-finite
section, every continuation and every local regularization, with line jets in every direction,
which are the constant-coefficient differential operators of IV.1.9 (d) evaluated along complex
lines.
