# Bernstein–Lapid, Theorem 2.3, for the Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance` states the results
of Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6) (number field case) for the adelic
Kazhdan–Patterson cover of `GL_r` over a number field `K` and its Borel Eisenstein series. The
data are those of `Langlands.KazhdanPatterson.KPEisensteinContinuationStatement`: the cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with the topology
`adelicTopology`, the Eisenstein series `WeilHilbertSymbol.kpNumberFieldEisensteinSeries` and the
sections `WeilHilbertSymbol.kpNumberFieldEisensteinSections`, all of the module
`Langlands.Covering.KazhdanPatterson.KPEisensteinSeries`. There are two statements:

- `KPCoverEisensteinInstanceStatement`, for sections finite under the archimedean standard
  compact subgroup;
- `KPCoverSmoothSectionsStatement`, for all sections. These are smooth and of finite level but
  in general not finite under the archimedean compact subgroup.

The module proves the comparison facts listed below. It proves neither statement, and it does
not prove that the projection `kpCoverProjection` is a finite central covering in the sense of
`IsFiniteCentralCovering`. All declarations are in the namespace `Langlands.KazhdanPatterson`.
The propositions with section data are in its sub-namespace `WeilHilbertSymbol`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  registered as `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33):
  §I.1, printed p.57, and §II.1, printed pp.107–109 and p.111. On p.107: the subgroup `H̃_{n,𝔸} Z̃_𝔸`, its quasicharacters `ω`
  with `ω ∘ i = ε` for a fixed injective `ε : μ_n → ℂˣ`, and the finite covering
  `G̃_𝔸 → G_𝔸`. On p.108: the twists `ω ω_s` with `s ∈ Φ(ℂ) = Φ(ℤ) ⊗ ℂ`, the complex
  span of the roots (p.57), which give the analytic structure of the component of `ω`; the
  right `K̃_𝔸`-smooth functions (smooth along the
  archimedean compact subgroup and invariant under an open subgroup of the finite one); the space
  `𝓕₀(ω)` of such functions with `f(bg) = (ω₀ δ^{1/2})(b) f(g)`, the fibre of a trivial
  holomorphic bundle over the parameters. On p.109: the Eisenstein series
  `E(g, ω, f₀) = ∑_{γ ∈ B_k \ G_k} f₀(γ g)`, its absolute convergence when `σ(ω) − ρ` is
  dominant, and its meromorphic continuation as a function on the bundle of all `𝓕₀(ω)` with
  values in the slowly increasing functions on `G_k \ G̃_𝔸`. On p.111: the normalized
  intertwining operator `I*_w` continues as a meromorphic operator.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
  Theorem 2.3, journal p.191, items (1), (3), (4), (6); the Corollary at the end of §8.6, p.226,
  and the proof of (6) in §8.6, pp.225–226; §3.1, p.192, meromorphic functions with values in a
  locally convex space. Theorem 2.3 is stated there for `G(𝔸)`. The same proof applies to finite
  central coverings, as the module `Langlands.Covering.CentralCoverEisensteinStatements`
  explains.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-hypotheses-notation`: I.1.1,
  printed p.2, finite central coverings of `G(𝔸)`. Their theory of automorphic forms and
  Eisenstein series is written for such coverings.
- The same book, registered as `moeglin-waldspurger-1995-spectral-decomposition`, chapter file
  `05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`: I.2.17, printed p.37, automorphic
  forms on `U(𝔸)M(k) \ G`.

## The cover over the group scheme `GL_r`

The general covering statements of `Langlands.Covering.CentralCover` concern a homomorphism
`π : E →* AdelicGroupPoints F G` for a group scheme `G` over `F`. The Kazhdan–Patterson cover
projects to the matrix group `AdelicGL K r`. The module compares the two:

- `kpLinearScheme K r`, the general linear group scheme
  `GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)`. An instance records that
  its underlying scheme is affine (`GroupScheme.GeneralLinear.isAffine_groupScheme`).
- The Library's `Langlands.Global.RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r`
  identifies the subgroup `AdelicGroupPoints.rationalSubgroup` of the scheme with
  `RationalGL K r`, and `adelicEquiv_rationalSubgroupEquiv` in the same namespace says that the
  isomorphism is compatible with the two embeddings into `GL_r(𝔸_K)`. The module uses both.
- `kpArchimedeanCompact K r`: the standard archimedean compact subgroup `K_∞`, orthogonal at the
  real places and unitary at the complex places. It is the preimage of
  `Langlands.Global.standardInfiniteCompact K r` under `GeneralLinearGroupPoints.infiniteEquiv`.
  This is the group `K_{𝔸,∞}` of Kazhdan–Patterson, p.108. The same subgroup, as the preimage
  under `GeneralLinearGroupPoints.infiniteHomeomorph`, is
  `Langlands.Automorphic.GroupSchemeFunctions.generalLinearStandardInfiniteCompact`.
- `kpCoverProjection D`: the projection `kpNumberFieldAdelicProjection D` of the cover, followed
  by the inverse of `GeneralLinearGroupPoints.adelicEquiv`.
- `kpCoverRationalLift D σ`: for a homomorphism `σ : RationalGL K r →* E`, the lift
  `σ ∘ rationalSubgroupEquiv` of the rational points of the scheme. It has the same image as
  `σ` (`range_kpCoverRationalLift`). If `σ` lies over the rational embedding, it is a rational
  lift in the sense of `IsRationalLift` (`isRationalLift_kpCoverRationalLift`). The
  Kazhdan–Patterson splitting
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` lies over the
  rational embedding by `WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift`.

The statements use the following predicates of the covering setting for
`π = kpCoverProjection D`: `IsInfiniteSubgroupFinite π K_∞` (the right translates by the
preimage of `K_∞` span a finite-dimensional space), `IsCoverAutomorphicFunctionOn`,
`IsSmoothFunction`, `IsCenterFinite`, `HasModerateGrowth`, `IsFiniteLevelSubgroup` and the
Fréchet spaces `UniformGrowthFrechetSpace`.

## Parameters, flat families and intertwining operators

The parameter is `ν ∈ ℂʳ`. It gives the quasicharacter `ω ‖·‖^ν` of `H̃_{n,𝔸} Z̃_𝔸`, where
`‖·‖^ν` is `∏ᵢ ‖tᵢ‖^{νᵢ}` on the diagonal entries `t`. So `ν` ranges over the unramified
characters of the diagonal torus, Bernstein–Lapid's `X_B = ℂʳ` for the Borel subgroup of `GL_r`.
The twists `ω_s` of Kazhdan–Patterson, p.108, with `s ∈ Φ(ℂ)`, are the `ν` with `∑ᵢ νᵢ = 0`. The
direction `(1, …, 1)` is the twist by `‖det‖^s`, which multiplies the Eisenstein series by
`‖det g‖^s` (see the page of `Langlands.KazhdanPatterson.KPEisensteinContinuationStatement`). The
helper definitions are:

- `IsKPRegularParameter R₀ ν`: `Re νᵢ − Re νᵢ₊₁ > R₀` for consecutive indices. For a section with
  real exponent `l`, the flat family has exponent `l + Re ν`. So for `R₀` large enough
  (depending on `l`), every `R₀`-regular `ν` lies in the range of absolute convergence
  `(l + Re ν)ᵢ − (l + Re ν)ᵢ₊₁ > 1` of Kazhdan–Patterson, p.109.
- `kpWeylParameter w ν`, the Weyl group action `(wν)ᵢ = ν(w⁻¹ i)`.
- `IsKPEisensteinContinuation p Eis f E'`: there is `R₀` such that `E' ν = Eis (F ν)` for every
  `R₀`-regular `ν` and every flat family `F` through `f` (`IsFlatBorelFamily`:
  `F ν g = ‖t(g)‖^ν f(g)` for every Iwasawa diagonal `t(g)` of the image of `g`). Here `Eis` is
  the actual series `kpNumberFieldEisensteinSeries`, so `E'` is the Eisenstein series
  `E(·, ω ‖·‖^ν, F ν)` on that range.
- `IsKPIntertwiningContinuation p I w f M'`: there is `R₀` such that, for every `R₀`-regular `ν`,
  every flat family `F` through `f`, every `g` and every Iwasawa diagonal `t` of the image of
  `g`, `I (F ν) g = ‖t‖^{wν} M' ν g`. Here `I` is the actual integral
  `borelIntertwiningIntegral` along the unipotent lifts
  `kpNumberFieldUnipotentLiftFamily`, for a Haar measure `haar` on `𝔸_K` with
  `IsCovolumeOneAdeleHaar haar`, giving `𝔸_K / K` volume one as the self-dual measure of
  Kazhdan–Patterson, p.109, does. Dividing by
  the height character of `wν` is the normalization of `Langlands.KazhdanPatterson.KPEisensteinContinuationStatement`:
  `M(w, ν) f` lies in the fixed space `𝓕₀(ʷω)` for every `ν`, so that the continuations of the
  intertwining operators are functions of `ν` with values in one space.
- `IsKPRootHyperplaneBounded Φ Dom`: near every `ν₀ ∈ ℂʳ` there are finitely many positive roots
  `(i, j)`, `i < j`, an exponent `m` and an open neighbourhood `W` of `ν₀` such that for every `g`
  the function `ν ↦ (∏ ((νᵢ − νⱼ) − (ν₀ᵢ − ν₀ⱼ)))^m Φ ν g` agrees on `W ∩ Dom` with a function
  holomorphic on `W`. The singular set of `Φ` is then contained, near `ν₀`, in finitely many
  root hyperplanes `νᵢ − νⱼ = const` through `ν₀`. This is the local form of the conclusion of
  Theorem 2.3 (6): the singularities lie on a locally finite family of root hyperplanes.
- `IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ E' P`: the Fréchet form of the Corollary
  of §8.6. Near every `ν₀` there are an open neighbourhood `W`, a growth exponent `R`, a
  finite-level subgroup `L` and a function `F'` on `W` with values in the Fréchet space
  `UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L`. `F'` is meromorphic on `W` with
  some domain `DW` (`IsMeromorphicOn`), and for `ν ∈ DW` the function underlying `F' ν` is
  `E' ν` and satisfies `P`.

Meromorphy is `IsMeromorphicOn` of `Langlands.Analysis.Meromorphic.AnalyticSystems` with the
model `𝓘(ℂ, Fin r → ℂ)`. A function is meromorphic with domain `U` when `U` is open and dense,
the function is holomorphic on `U`, and near every point it agrees on `U` with a quotient of
holomorphic functions whose denominator is not identically zero.

## Sections finite under `K_∞`

In the section variables of `WeilHilbertSymbol` (the data of
`KPEisensteinContinuationStatement`: `hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar`), let `ω` be
a quasicharacter with `IsKPNumberFieldEisensteinCharacter` and real exponent `l`, let
`f ∈ 𝓕₀(ω)` be finite under `K_∞`, and let `w` be a permutation with `ω₁` conjugate to `ω` by
`σ(P_w)` (`IsConjugateCharacter`, so `ω₁ = ʷω`).

- `KPCoverEisensteinMeromorphicContinuation` (Theorem 2.3 (1), Fréchet form): for every choice
  of the group-scheme data `rho hN hrho hsmooth hcalc` of `GL_r` there is `E'`, equal to the
  Eisenstein series of the flat family through `f` on a regular range, that is meromorphic in
  the Fréchet form, with values at its regular points automorphic on `σ(GL_r(K)) \ E`
  (`IsCoverAutomorphicFunctionOn` with `K_∞`).
- `KPCoverIntertwiningMeromorphicContinuation` (Theorem 2.3 (3)): there are finitely many
  sections `ψ i ∈ 𝓕₀(ω₁)`, finite under `K_∞`, and functions `coeff i` meromorphic on `ℂʳ`
  with one domain `Dc`, such that `M(w, ν) f = ∑ i, coeff i ν • ψ i` on a regular range. This
  is the form of the continuation of operators on `K`-finite vectors. The sections of `𝓕₀(ω₁)`
  of a given `K_∞`-type and a given level form a finite-dimensional space that contains
  `M(w, ν) f` for every `ν`.
- `KPCoverFunctionalEquation` (Theorem 2.3 (4)): for every continuation `EP` of `E(f, ν)`,
  meromorphic in `ν` at every `g` with domain `DP`; every finite family `ψ i ∈ 𝓕₀(ω₁)` (not
  required to be `K_∞`-finite) with functions `coeff i` meromorphic with one domain `Dc` such
  that `M(w, ν) f = ∑ i, coeff i ν • ψ i` on a regular range; and every family of continuations
  `EQ i` of `E(ψ i, ν)`, meromorphic at every `g` with one domain `DQ`:
  `EP ν g = ∑ i, coeff i ν * EQ i (wν) g` for `ν ∈ DP ∩ Dc` with `wν ∈ DQ`. This is
  `E(f, ν) = E(M(w, ν) f, wν)` by linearity of the series in the section.
- `KPCoverRootHyperplaneSingularities` (Theorem 2.3 (6)): for every permutation `w`, every
  finite family of functions `ψ i` on `E` (no condition on them) and functions `coeff i`
  meromorphic with one domain `Dc` such that `M(w, ν) f = ∑ i, coeff i ν • ψ i` on a regular
  range, the sum `ν ↦ ∑ i, coeff i ν • ψ i` is root-hyperplane bounded on `Dc`; and every
  continuation `EP` of `E(f, ν)`, meromorphic at every `g` with domain `DP`, is root-hyperplane
  bounded on `DP`. No conjugate character enters this statement.

`KPCoverEisensteinInstanceStatement` asserts the conjunction of the four for every number field
`K`, every `n` with a primitive `n`-th root of unity in `K`, all data of
`KPEisensteinContinuationStatement`, every injective `ε` and every covolume-one Haar measure
`haar`.

The continuations in the hypotheses are arbitrary functions with the stated properties, not
chosen ones. A meromorphic function is determined on its domain by its values on a nonempty open
set. So each such `EP` agrees on `DP` with the continuation of `E(f, ν)`, and each expansion with
the continuation of `M(w, ν) f` on `Dc`. The coefficients themselves need not be determined,
since the `ψ i` need not be linearly independent. For this reason the root-hyperplane conclusion
concerns the sum `∑ i, coeff i ν • ψ i`, not the individual coefficients.

For these sections the propositions are the specializations of the covering statements of
`Langlands.Covering.CentralCoverEisensteinStatements` to the Borel subgroup. A `K_∞`-finite
`f ∈ 𝓕₀(ω)` is an automorphic form on `Ũ(𝔸) T(K) \ E` in the sense of Mœglin–Waldspurger
(I.2.17, p.37). It is left invariant under the lifts of `T(K)` and `U(𝔸)` by the definition of
`𝓕₀(ω)`, and it is `𝔷`-finite because `Z(𝔤)` acts by a scalar on functions that transform on
the left by a character of the identity component of the torus. It has moderate growth, being
bounded on the preimage of the standard maximal compact subgroup and transforming on the left by
a quasicharacter of the torus. The module states these
specializations directly in the coordinates and with the series and integrals of
Kazhdan–Patterson. It does not derive them from the general statements.

## All sections

The objects of Kazhdan and Patterson are the spaces `𝓕₀(ω)` of all right `K̃_𝔸`-smooth sections
(p.108), not only the `K_∞`-finite ones, and their meromorphic continuation (p.109) is for all
sections. The second statement extends Theorem 2.3 to them. The values of the continuation are
then not `K_∞`-finite, so they are not automorphic forms. They are smooth, `𝔷`-finite and of
moderate growth, and they lie in one Fréchet space of uniform moderate growth locally in `ν`.

- `KPCoverSmoothEisensteinMeromorphicContinuation`: for every `ω` (with an exponent `l`) there
  are a family `Eis f` and one open dense set `U ⊆ ℂʳ` such that, for every `f ∈ 𝓕₀(ω)`,
  `Eis f` is `E(f, ν)` on a regular range, `ν ↦ Eis f ν g` is meromorphic with domain of
  holomorphy `U` for every `g`, and, for all group-scheme data `rho hN hrho hsmooth hcalc`,
  `Eis f` is meromorphic in the Fréchet form with values at its regular points satisfying
  `IsSmoothFunction`, `IsCenterFinite` and `HasModerateGrowth`. The one domain `U` for all
  sections is Kazhdan–Patterson's continuation of `E` as a meromorphic function on the bundle
  `U × 𝓕₀(U)` (p.109). Only openness and density of `U` are asserted.
- `KPCoverSmoothIntertwiningMeromorphicContinuation`: for every `ω`, `w` and `ω₁ = ʷω` there
  are a family `Mw f` and one open dense set `U` such that, for every `f ∈ 𝓕₀(ω)`,
  `ν ↦ Mw f ν g` is meromorphic with domain `U` for every `g`, `Mw f ν ∈ 𝓕₀(ω₁)` for `ν ∈ U`,
  and `Mw f` is `M(w, ν) f` on a regular range. This is the continuation of the intertwining
  operator as a meromorphic operator (Kazhdan–Patterson, p.111). Without `K_∞`-finiteness there
  is no finite expansion, so the continuation is a function of `ν` with values in `𝓕₀(ω₁)`.
- `KPCoverSmoothFunctionalEquation`: take a continuation `EP` of `E(f, ν)` with domain `DP`, a
  continuation `M'` of `M(w, ν) f` with domain `DM` and values in `𝓕₀(ω₁)` on `DM`, and a
  family `EQ h` of continuations of `E(h, ν)` for all `h ∈ 𝓕₀(ω₁)` with one domain `DQ`.
  Then `EP ν = EQ (M' ν) (wν)` for `ν ∈ DP ∩ DM` with `wν ∈ DQ`. The right side evaluates the
  continuation for the section `M' ν` at the parameter `wν`, so the section varies with `ν`.
  The identity of meromorphic functions holds because the continuations are holomorphic in the
  section and the parameter together. This uses one domain `DQ` for all sections, as in
  Kazhdan–Patterson, p.109, and in `KPEisensteinContinuationStatement`. With a domain depending
  on the section, `EQ (M' ν)` could take arbitrary values at the points of `DQ` where the
  continuation for `M' ν` is not given, and the pointwise identity would fail. The hypotheses
  are met by the families of the two continuation statements above: `Eis f` (for `ω`) and
  `Mw f` as `EP` and `M'`, and the family `Eis` for `ω₁` as `EQ`, with its one domain.
- `KPCoverSmoothRootHyperplaneSingularities`: every continuation `M'` of `M(w, ν) f`,
  meromorphic at every `g` with domain `DM`, is root-hyperplane bounded on `DM`, and every continuation `EP` of `E(f, ν)` is
  root-hyperplane bounded on `DP`.

`KPCoverSmoothSectionsStatement` asserts the conjunction of the four, with the same
quantification over the data as `KPCoverEisensteinInstanceStatement`.

## Relation to `KPEisensteinContinuationStatement`

`Langlands.KazhdanPatterson.KPEisensteinContinuationStatement` asserts the existence of
continuations `Eis` and `Mw` with one domain of holomorphy for each `ω`, the functional
equations and the cocycle relation of the intertwining operators. The all-sections statement
asserts continuations with one domain for each `ω` in the same way. The present statements differ
in three ways. They carry the Fréchet form of the continuation, with values that are automorphic
(`K_∞`-finite case) or smooth, `𝔷`-finite and of moderate growth (all sections). They state the
root-hyperplane singularities. And they state the functional equation for every continuation
with the stated properties, rather than for chosen ones.

## The expected proof

Bernstein and Lapid prove Theorem 2.3 for `G(𝔸)`. The page of
`Langlands.Covering.CentralCoverEisensteinStatements` explains why their argument applies to
finite central coverings. For the Kazhdan–Patterson cover, reduction theory holds by
Kazhdan–Patterson, p.107, since `G̃_𝔸 → G_𝔸` is a finite covering. For sections that are not
`K_∞`-finite, one route is the Fréchet form itself: the continuation is given by operators on
the smooth sections that depend meromorphically on `ν`, and the `K_∞`-finite sections are dense
among the smooth ones.
