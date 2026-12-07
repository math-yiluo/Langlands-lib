# The split component, `⁰G`, central characters and the test functions `C_c^∞(G, χ)`

Module `Langlands.Representation.RealReductive.SplitComponent`, namespace
`Langlands.RealReductive`. For a linear real reductive group
`R : RealReductiveGroup 𝔸 G` (module `Langlands.Representation.RealReductive.Basic`), with
its Lie algebra `R.lieAlgebra`, exponential map `R.exp`, exponential charts
`R.expChartedSpace` and the `-1`-eigenspace `R.pSpace` of the Cartan involution (module
`Langlands.Representation.RealReductive.LieAlgebra`), the module defines

- the standard split component `𝔰 = 𝔭 ∩ 𝔷(𝔤)` of the Lie algebra, `R.lieSplitComponent`;
- the standard split component `S = exp 𝔰` of `G`, `R.splitComponent`;
- the group `⁰G`, `R.zeroGroup`;
- central characters of representations of `G`, `HasCentralCharacter R π χ`;
- the space `C_c^∞(G, χ)` of test functions for a character `χ` of `S`, `TestFunction R χ`.

Every definition is made for every `R`, with no hypothesis on the action of `G` on the
centre of its Lie algebra and no connectedness hypothesis.

## Sources

Wallach, *Real Reductive Groups I* (1988), §2.2.1, printed p. 48: "Let `𝔷(𝔤) = 𝔷` be the
center of `𝔤`. Then `θ(𝔷) = 𝔷`. Hence `𝔷 = 𝔨 ∩ 𝔷 ⊕ 𝔭 ∩ 𝔷`. We set `𝔰 = 𝔭 ∩ 𝔷`. Then `𝔰` is
called a *standard split component of* `𝔤`. Here standard is relative to a choice of `θ`.
Set `G⁺ = {g ∈ G | Ad(g)|_𝔷 = I}`."

§2.2.2, printed p. 48: "We set `X(G)` equal to the set of all continuous homomorphisms of
`G` into the multiplicative group, `ℝ*`, of non-zero real numbers. We set
`⁰G = {g ∈ G | χ(g)² = 1 for all χ ∈ X(G)}`. Put `S(G) = S = exp(𝔰)`. Then `S` is called
a *standard split component of* `G`." The Lemma of §2.2.2 (proof on printed pp. 48–49)
says that `S × ⁰G⁺ → G⁺`, `(s, g) ↦ s g`, is a surjective Lie group isomorphism. §2.2.3,
printed p. 49, gives the examples `⁰GL(n, ℝ) = {g | det(g)² = 1}` and
`⁰GL(n, ℂ) = {g | |det(g)| = 1}`, with `S` the positive real scalars in both.

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed. (2000): 0.1.6, printed p. 2, defines
`⁰G = ⋂_{χ ∈ X(G)} ker |χ|` for a Lie group `G`, with `X(G)` the continuous homomorphisms
into `ℝ*`, and notes that it is a normal subgroup. 0.2.7, printed p. 4, defines a central
character of a `(𝔤, K)`-module as a character `ω_π` of the group `Z(𝔤, K)` of central
elements of `K` acting trivially on `𝔤` with `π(z) = ω_π(z) · Id`; 0.2.8, on the same page,
attaches to an irreducible unitary representation the character `ω_π` of the centre
`C(G)` of `G` with `π(z) = ω_π(z) · Id`. 0.3.2, printed p. 5, defines the split component of
`G` (the identity component of the greatest split torus in the centre) and states that `G`
is the direct product of its split component and `⁰G`, for the groups of connected type
of 0.3.1.

Clozel–Delorme, *Pseudo-coefficients et cohomologie des groupes réductifs réels*, C. R.
Acad. Sci. Paris 300 (1985), remark on printed p. 387: if `G` has a non-compact centre `C`
and representations square integrable modulo the centre, the analogue of part (ii) of
their theorem holds for representations of fixed central character `χ`, with a function
`f` "à support compact modulo `C` et se transformant sous `C` selon `χ⁻¹`".

## The exponential on commuting elements

- `RealReductiveGroup.exp_zero`: `R.exp 0 = 1`.
- `RealReductiveGroup.exp_add_of_commute`: if `X, Y ∈ R.lieAlgebra` commute in `𝔸`, then
  `R.exp (X + Y) = R.exp X * R.exp Y`.
- `RealReductiveGroup.exp_neg`: `R.exp (-X) = (R.exp X)⁻¹`.

Proofs: `toUnits` is injective, and the value of `toUnits (R.exp X)` in `𝔸` is
`NormedSpace.exp X` (`coe_toUnits_exp`). The identities are then `NormedSpace.exp_zero` and
`Langlands.LinearLieGroup.exp_add_of_commute'` (module
`Langlands.Geometry.Manifold.LinearLieGroup.Exponential`) for the normed algebra
`moduleNormedAlgebra 𝔸`; `exp_neg` follows from `exp_add_of_commute` applied to `X` and
`-X`.

## The split component of the Lie algebra

- `RealReductiveGroup.commute_of_mem_center`: an element `X` of the centre
  `LieAlgebra.center ℝ R.lieAlgebra` commutes in `𝔸` with every `Y ∈ R.lieAlgebra`, since
  the bracket is the commutator `X Y - Y X` (`LieSubalgebra.coe_bracket`,
  `LieRing.of_associative_ring_bracket`).
- `RealReductiveGroup.lieSplitComponent : Submodule ℝ R.lieAlgebra` is
  `R.pSpace ⊓ (LieAlgebra.center ℝ R.lieAlgebra).toSubmodule`: Wallach's `𝔰 = 𝔭 ∩ 𝔷`, with
  `𝔭 = {X | X† = X}` the `-1`-eigenspace of `θ(X) = -X†` (`R.pSpace`). The module does not
  prove Wallach's decomposition `𝔷 = 𝔨 ∩ 𝔷 ⊕ 𝔭 ∩ 𝔷`.
- `mem_lieSplitComponent` (`X ∈ 𝔭` and `X` central) and
  `mem_lieSplitComponent_iff_commute` (`X† = X` and `X` commutes in `𝔸` with every element of
  `R.lieAlgebra`).
- `commute_of_mem_lieSplitComponent` and **`lie_eq_zero_of_mem_lieSplitComponent`**: `𝔰` is
  abelian, `⁅X, Y⁆ = 0` for `X, Y ∈ 𝔰`, since `𝔰` lies in the centre.

## The split component of `G`

- `RealReductiveGroup.splitComponent : Subgroup G` has carrier
  `R.exp '' R.lieSplitComponent`, Wallach's `S = exp(𝔰)`. It contains `1 = exp 0`; it is
  closed under products because `exp X * exp Y = exp (X + Y)` for `X, Y ∈ 𝔰`, which commute
  (`exp_add_of_commute`); and under inverses by `exp_neg`.
- `mem_splitComponent` (`g = exp X` for some `X ∈ 𝔰`) and `exp_mem_splitComponent`.

The module does not prove that `S` is closed, that `exp` is injective on `𝔰`, or that `S`
is central in `G`.

## The group `⁰G`

- `RealReductiveGroup.zeroGroup : Subgroup G` has carrier
  `{g | ∀ χ : G →* ℝˣ, Continuous χ → χ g ^ 2 = 1}`, Wallach's definition. The topology of
  `ℝˣ` is Mathlib's topology on units; by Mathlib's `Units.isEmbedding_val₀` it is the
  subspace topology of `ℝ ∖ {0}`, so these `χ` are Wallach's `X(G)`. The condition depends
  only on the topological group `G`, not on the rest of `R`.
- `mem_zeroGroup`, and `mem_zeroGroup_iff_abs`: `g ∈ ⁰G` if and only if `|χ(g)| = 1` for
  every continuous `χ`, Borel–Wallach's form `⋂ ker |χ|` (by `sq_eq_sq_iff_abs_eq_abs` and
  `sq_abs`).
- `zeroGroup_normal`: `⁰G` is normal, since `χ(h g h⁻¹) = χ(g)` in the commutative group
  `ℝˣ`.
- `isClosed_zeroGroup`: `⁰G` is closed, the intersection over continuous `χ` of the
  preimages of `{1}` under `g ↦ χ(g)²`.

## Central characters

`HasCentralCharacter R π χ`, for a representation `π : Representation ℂ G V` and a
homomorphism `χ : Subgroup.center G →* ℂˣ`, says that `π z v = χ z • v` for every `z` in the
centre `Subgroup.center G` of `G` and every `v ∈ V`. It is the group-level form of
Borel–Wallach's central character, on the whole centre of `G` as in 0.2.8 (the `(𝔤, K)`-module
version of 0.2.7 uses the subgroup `Z(𝔤, K)`). No continuity of `χ` is required. The structure
`R` only fixes the group `G`; the condition does not use it.

## Test functions

`TestFunction R χ : Submodule ℂ (G → ℂ)`, for a homomorphism
`χ : R.splitComponent →* ℂˣ`, is the space `C_c^∞(G, χ)`. A function `f : G → ℂ` belongs to
it (`mem_testFunction`) when

1. `f` is smooth for the exponential charts: with `moduleNormedRing 𝔸`,
   `moduleNormedAlgebra 𝔸` and `R.expChartedSpace` installed,
   `ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f` (`G` is a smooth manifold for these charts by
   `R.isManifold`);
2. the restriction `fun g : R.zeroGroup => f g`, on `⁰G` with the subspace topology, has
   compact support (`HasCompactSupport`);
3. `f (a * g) = χ a * f g` for every `a ∈ R.splitComponent` and `g ∈ G`.

The three conditions are preserved by sums and complex multiples (`ContMDiff.add`,
`ContDiff.comp_contMDiff` with `contDiff_const_smul`, `HasCompactSupport.add`,
`HasCompactSupport.mul_left`), so they define a complex subspace; an element can be written
`f ∈ TestFunction R χ` or `f : TestFunction R χ`.

*Comparison with the source.* Clozel–Delorme take `f` compactly supported modulo the centre
`C` and transforming under `C` by `χ⁻¹` for representations of central character `χ`. Here
the covariance is under the split component `S`, by the character `χ` itself; a
representation `π` whose restriction to `S` is `χ⁻¹` then makes `f(g) π(g)` invariant under
`g ↦ a g`, `a ∈ S`, since `f(a g) π(a g) = χ(a) χ(a)⁻¹ f(g) π(g)`. The compact-support
condition is placed on `⁰G`. When multiplication `S × ⁰G → G` is an isomorphism of
topological groups (Wallach's Lemma 2.2.2 for `G = G⁺`; Borel–Wallach 0.3.2 for groups of
connected type), the support of a covariant `f` is the product of `S` and the support of the
restriction of `f` to `⁰G` (as `χ(a) ≠ 0`), so it is compact modulo `S` exactly when that
restriction has compact support. This module does not prove the product decomposition.

## Without the hypothesis `G = G⁺`

The definitions do not assume that `G` acts trivially on the centre of its Lie algebra, and
then `S` need not be central and `S × ⁰G → G` need not be injective. The design note
`notes/representation/real-reductive-groups-design.md` (§1.7) gives the orthogonal group
`G ⊆ GL₂(ℝ)` of the form `J = [[0, 1], [1, 0]]`: its Lie algebra is spanned by
`X = diag(1, -1) ∈ 𝔭`, so `S` is the positive diagonal subgroup, conjugation by `J` inverts
it, and every continuous `χ : G → ℝˣ` has `χ² = 1` on `G`, so `⁰G = G`. The covariance in
`TestFunction R χ` is under left translation by `S`, as written above.

## Relation to the similitude group

The Library's `Langlands.Shimura.KottwitzReal.HasCentralCharacter σ τ χ` (module
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`) is the same predicate as
`HasCentralCharacter` for the group `σ.Points ℝ`: `τ z x = χ z • x` for `z` in
`Subgroup.center (σ.Points ℝ)`. The structure `Langlands.Shimura.KottwitzReal.TestFunction σ χ`
of that module is the analogue of `TestFunction`: there `⁰G` is `normOne σ` (multipliers `ν`
with `ν² = 1`), the role of `S` is played by the positive real scalars `scalarPoint σ r`,
`r > 0`, with `χ` a character of the whole centre evaluated at `scalarCentral σ r`, and
smoothness is `σ.IsSmoothReal` (smoothness in linear coordinates of `ℝ ⊗[ℚ] A`). This module
does not prove these identifications.
