# Convergence, meromorphic continuation and composition of real intertwining integrals

Module `Langlands.Representation.RealReductive.IntertwiningStatements`, namespace
`Langlands.RealReductive`. It states, as `Prop`-valued definitions, three properties of the
standard intertwining integrals

`(A(w, σ, ν) F)(g) = ∫_{N̄̃ ∩ w⁻¹ Ñ w} F(g w n̄) dn̄`

between smooth parabolically induced representations of a finite central covering of a
linear real reductive group: convergence on a translate of the positive cone, meromorphic
continuation on all smooth vectors with singularities on root hyperplanes that do not
depend on the vector, and composition when lengths add. The module proves none of them; it
proves only `realIntertwiningStatements_of`, which bundles the three general statements
for one group and covering. No statement assumes convergence, continuation, composition or
growth: those are conclusions only.

The objects are those of `Langlands.Representation.RealReductive.SmoothInduction` and
`Langlands.Representation.RealReductive.Parabolic`: `inducedSmooth p σ ν` (induced
picture, Knapp's (7.2)), `CompactPicture p σ` (compact picture with its `C^∞` topology),
`intertwiningIntegral`, `intertwiningDomain p w = N̄̃ ∩ w⁻¹ Ñ w`, `weylRep p w σ = wσ`, the
parameter space `𝔞*_ℂ = P.ComplexDual`, `positiveConeTranslate`,
`IsLocallyFiniteRootHyperplaneFamily` and `length`. Holomorphy and meromorphy are those of
the module `Langlands.Analysis.Meromorphic.AnalyticSystems`, for the model `𝓘(ℂ, 𝔞*_ℂ)`:

- `IsHolomorphicOn f U`: `s ↦ λ(f s)` is complex differentiable on `U` for every
  continuous linear functional `λ` (weak holomorphy, Bernstein–Lapid §3.1);
- `IsHolomorphicOperatorFamilyOn A U`: `s ↦ A s v` is holomorphic on `U` for every `v`;
- `IsMeromorphicOn f U`: `U` is open and dense, `f` is holomorphic on `U`, and near each
  point `g • f = h` on `U` for a holomorphic scalar `g` that is not identically zero and a
  holomorphic `h`. For `U` the complement of a locally finite family of hyperplanes, this
  says `f` is meromorphic on `𝔞*_ℂ` with singularities in the family.

## Standing data

`R : RealReductiveGroup 𝔸 G`; a topological group `Gcov` with `p : Gcov →* G`; a parabolic
pair `P` of `R`; a complex normed space `E` and `σ : M̃ →* (E →L[ℂ] E)`; for the
definitions in `ParabolicPair`, a measurable structure on `Gcov` with `BorelSpace Gcov`.
`coverWeylParam p w ν = wν = ν ∘ Ad(p w)⁻¹` is the parameter of the target.

## `ParabolicPair.IsIntertwiningContinuation p σ w μ 𝓗 A`

For a measure `μ` on `N̄̃_w`, a set `𝓗` of subsets of `𝔞*_ℂ` and a family
`A : 𝔞*_ℂ → (CompactPicture p σ →L[ℂ] CompactPicture p (wσ))`:

1. `𝓗` is a locally finite family of affine root hyperplanes;
2. `A` is a holomorphic operator family on the complement of `⋃ 𝓗`;
3. for some `c`, at every `ν` off `⋃ 𝓗` with `ν ∈ positiveConeTranslate c`, every `f` in
   the compact picture and every `F ∈ inducedSmooth p σ ν` with `F|K̃ = f`: the integrand
   `n ↦ F(g w n)` is `μ`-integrable for every `g ∈ Gcov`, and `A ν f` is the restriction to
   `K̃` of the integral `g ↦ ∫ F(g w n) dμ(n)`.

Each `A ν` is a continuous linear operator between the compact pictures of `σ` and of
`wσ`, so the hyperplanes and the operators are the same for every smooth vector.
Agreement with the integral is asked on the intersection of a cone translate with the
complement of `⋃ 𝓗`, a nonempty open set since the complement is dense. The complement of
a locally finite family of complex affine hyperplanes is connected (they have real
codimension two), so by analytic continuation two continuations, with families `𝓗` and
`𝓗'`, agree at every `ν` outside `⋃ 𝓗 ∪ ⋃ 𝓗'`. On the hyperplanes the value `A ν` is not
constrained.

## `ParabolicPair.IntertwiningConvergence p σ w`

For every Haar measure `μ` on `N̄̃_w` there is `c ∈ ℝ` such that

- for every `ν ∈ positiveConeTranslate c` and every `F ∈ inducedSmooth p σ ν`:
  `n ↦ F(g w n)` is integrable for every `g`; for every compact `C ⊆ Gcov` there is one
  integrable `h` with `‖F(g w n)‖ ≤ h(n)` for all `g ∈ C` (absolute convergence, locally
  uniformly in `g`); and the integral `g ↦ ∫ F(g w n) dμ(n)` lies in
  `inducedSmooth p (wσ) (wν)`;
- there is a family `A` of continuous operators from the compact picture of `σ` to that of
  `wσ`, holomorphic on `positiveConeTranslate c`, with `A ν f` the restriction to `K̃` of
  the integral of the `F ∈ inducedSmooth p σ ν` with `F|K̃ = f`.

Source: Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition 7.8 and
(7.30), printed p. 181: for minimal parabolic subgroups and `w ∈ N_K(𝔞)`, the integral
`A_S(w, σ, ν)` converges for continuous `F` when `⟨Re ν, β⟩ > 0` for every positive `β`
with `wβ < 0`, and intertwines `U(S, σ, ν)` with `U(S, wσ, wν)` ((7.29)). That condition
holds on the cone `positiveConeTranslate 0`. Continuity on the smooth vectors and
holomorphy in `ν` are part of the continuation results cited below.

## `ParabolicPair.IntertwiningMeromorphicContinuation p σ w`

For every Haar measure `μ` on `N̄̃_w` there are `𝓗` and `A` with
`IsIntertwiningContinuation p σ w μ 𝓗 A`, and:

- for every `f` in the compact picture, `ν ↦ A ν f` is meromorphic on `𝔞*_ℂ` and
  holomorphic off `⋃ 𝓗` (`IsMeromorphicOn … (⋃₀ 𝓗)ᶜ`);
- for every `f` there is `Φ : 𝔞*_ℂ → Gcov → E` with `Φ ν ∈ inducedSmooth p (wσ) (wν)` and
  `Φ ν|K̃ = A ν f` for `ν` off `⋃ 𝓗`, such that `ν ↦ Φ ν g` is meromorphic and
  holomorphic off `⋃ 𝓗` for every `g ∈ Gcov`.

The second clause is the value at every group element: `Φ ν` is the induced-picture
function with parameter `wν` whose restriction to `K̃` is `A ν f`, and it is unique off
`⋃ 𝓗` (restriction to `K̃` is injective on `inducedSmooth p (wσ) (wν)` by the decomposition
`Gcov = K̃ M̃ Ã Ñ`).

Source: Knapp (1986), Theorem 7.12 and Corollary 7.13, printed pp. 184–185: for a minimal
parabolic subgroup, `A_S(w, σ, ν)` on the `C^∞` vectors in the compact picture extends
meromorphically in `ν`, via the factorization into simple reflections (Proposition 7.10)
and the real-rank-one case. For general parabolic subgroups the meromorphic continuation is
due to Knapp–Stein and to Vogan–Wallach, *Intertwining operators for real reductive
groups*, Adv. Math. 82 (1990), 203–243; that paper was not consulted for this module, and
the statement follows the form of Knapp's results. The statement asks only for some
locally finite family of affine root hyperplanes, depending on `σ` and `w` and not on the
vector.

## `ParabolicPair.IntertwiningComposition p σ w₁ w₂`

If `length(w₁ w₂) = length(w₁) + length(w₂)` (lengths of the images in `N_K(𝔞)`), then for
all Haar measures `μ₁`, `μ₂`, `μ₁₂` on `N̄̃_{w₁}`, `N̄̃_{w₂}`, `N̄̃_{w₁w₂}` such that the image
of `μ₁₂` in `Gcov` is the image of `μ₁ × μ₂` under `(n₁, n₂) ↦ w₂⁻¹ n₁ w₂ n₂`, there are
continuations `A₁` (for `w₂σ` and `w₁`, with `μ₁`), `A₂` (for `σ` and `w₂`, with `μ₂`) and
`A₁₂` (for `σ` and `w₁w₂`, with `μ₁₂`), each satisfying `IsIntertwiningContinuation` with
its own hyperplane family, such that

`(A₁₂ ν f)(k) = (A₁ (w₂ν) (A₂ ν f))(k)` for every `k ∈ K̃`

whenever `ν ∉ ⋃ 𝓗₂`, `w₂ν ∉ ⋃ 𝓗₁` and `ν ∉ ⋃ 𝓗₁₂`. The target of `A₁₂` is the compact
picture of `(w₁w₂)σ` and that of `A₁ ∘ A₂` is the compact picture of `w₁(w₂σ)`; these
representations are equal, `m ↦ σ(w₂⁻¹ w₁⁻¹ m w₁ w₂)`, but the types differ, so the
equation compares the underlying functions on `K̃`.

The condition on measures is the change of variables behind the formula: when lengths add,
`(n₁, n₂) ↦ w₂⁻¹ n₁ w₂ n₂` maps `N̄̃_{w₁} × N̄̃_{w₂}` bijectively onto `N̄̃_{w₁w₂}`, and for
`F` in the convergence range

`∫_{N̄̃_{w₁}} ∫_{N̄̃_{w₂}} F(g w₁ n₁ w₂ n₂) dn₂ dn₁ = ∫_{N̄̃_{w₁w₂}} F(g w₁ w₂ n) dn`.

A Haar measure `μ₁₂` with this property exists (the image of a product of Haar measures
under this bijection is a Haar measure), so the hypothesis restricts only the
normalization.

Source: Knapp (1986), Proposition 7.10 (b), (7.34), printed p. 182:
`A_S(w₁w₂, σ, ν) = A_S(w₁, w₂σ, w₂ν) A_S(w₂, σ, ν)` whenever `l(w) = l(w₁) + l(w₂)`,
for a minimal parabolic and Haar measures normalized compatibly (formula (7.31)).

## General statements

`RealIntertwiningConvergenceStatement`, `RealIntertwiningMeromorphicContinuationStatement`
and `RealIntertwiningCompositionStatement` (universe parameters `u, v, u₁, u₂` for `𝔸`, `G`,
`Gcov`, `E`) quantify over every `𝔸`, `G`, `R : RealReductiveGroup 𝔸 G`, topological group
`Gcov` and `p : Gcov →* G` with `IsFiniteCentralCover p`, every parabolic pair `P`, every
finite-dimensional complex normed space `E` and every continuous `σ : M̃ →* (E →L[ℂ] E)`,
and every `w` (resp. `w₁, w₂`) in `p⁻¹(N_K(𝔞))`. They assert the corresponding
`ParabolicPair` property with `Gcov` given the Borel σ-algebra. Linear groups are the case
`p = MonoidHom.id G` (`isFiniteCentralCover_id`).

`RealIntertwiningStatements R p` asserts the three properties for one `R` and `p`, for all
`P`, `σ` and Weyl elements, and `realIntertwiningStatements_of` derives it from the three
general statements and `IsFiniteCentralCover p`. The instance modules
`Langlands.Representation.RealReductive.Instances.IntertwiningGeneralLinear` and
`Langlands.Representation.RealReductive.Instances.IntertwiningKazhdanPatterson` use this
form.

## Scope

- The representation `σ` of `M̃` is finite dimensional and continuous. For a minimal
  parabolic subgroup `M` is compact, hence so is `M̃` (the kernel of `p` is finite), and
  every irreducible continuous `σ` is finite dimensional; this includes the genuine
  representations of the covering torus of the double cover of `GL_r(ℝ)`, where `M̃` is
  the preimage of the diagonal matrices with entries `±1`. For a general parabolic subgroup the
  theory applies to admissible, possibly infinite-dimensional, `σ` (for example discrete
  series of `M`); the statements here do not cover those.
- The statements quantify over all such `σ`, genuine or not; the genuine ones (`IsGenuine`
  in `SmoothInduction`) are a special case.
- Weyl elements are elements of `p⁻¹(N_K(𝔞))`, not classes; the operators depend on the
  representative through `wσ` and through `μ`, and the statements hold for every
  representative.
- Haar measures are quantified, not fixed; each statement holds for every Haar measure on
  `N̄̃_w` (the composition statement for compatible triples).
