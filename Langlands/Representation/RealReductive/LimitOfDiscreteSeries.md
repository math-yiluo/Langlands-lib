# Limits of discrete series, nondegenerate limits and fine limits

Module `Langlands.Representation.RealReductive.LimitOfDiscreteSeries`, namespace
`Langlands.RealReductive`. It defines the limits of discrete series of a real reductive group
with a compact Cartan subalgebra, after Knapp 1986, §XII.7, printed p. 460, and the
nondegenerate and fine limits of a possibly disconnected group assembled from them. These are
the first three predicates of the item D7.2 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP7). A Greek `λ` is written
`lam` in Lean, and `Δ⁺` is written `Δ`.

Notation. `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with Lie algebra
`𝔤 = R.lieAlgebra`, compact part `𝔨 = R.realKAlgebra`, complexification
`𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`, maximal compact subgroup `K = R.maximalCompact` and
centre `Z(𝔤_ℂ) = R.envelopingCenter` (module `…RealReductive.LieAlgebra`), and
`⁰G = R.zeroGroup` (module `…RealReductive.SplitComponent`). Hilbert representations,
`IsIrreducible` and `toFrechet` are those of the module `…RealReductive.Representation`. The
module uses

- from `…RealReductive.CompactCartan`: compact Cartan subalgebras `R.IsCompactCartan 𝔥`
  (a Cartan subalgebra of `𝔤` contained in `𝔨`), the compact Cartan subgroup, and the identity
  component `R.identityComponent : RealReductiveGroup 𝔸 (Subgroup.connectedComponentOfOne G)`;
- from `…RealReductive.HarishChandraParameter`: root spaces `rootSpace`, roots `IsRoot`, compact
  roots `IsCompactRoot`, positive systems `IsPositiveSystem`, simple roots `IsSimpleRoot`, the
  pairing `rootPairing` (`⟨λ, α⟩`), dominance `IsDominant`, regular parameters
  `IsRegularParameter`, analytically integral forms `IsAnalyticallyIntegral` (differentials of
  continuous characters of the compact Cartan subgroup), Harish-Chandra parameters
  `IsHarishChandraParameter`, and realized reflections `IsRealizedReflection`;
- from `…RealReductive.DiscreteSeriesParameter`: the infinitesimal character of a parameter
  `IsInfinitesimalCharacterOfParameter` and the discrete series of a regular parameter
  `IsDiscreteSeriesOfParameter`;
- from `…RealReductive.HarishChandraModule`: the space `harishChandraSpace R π` of smooth
  `K`-finite vectors and the predicate `IsHarishChandraModuleOf`;
- from `…RealReductive.TensoringFunctor`: `IsTensoringImage`, Zuckerman's tensoring functor
  `p_χ(X ⊗ F)` as a predicate.

The design note's other D7.2 items, `IsBasicData`, `IsFineBasicData` and
`basicRepresentation`, concern the zero Levi group `M` of a parabolic pair and are not defined in
this module.

## Restriction to a subgroup on a closed invariant subspace

`HilbertRepresentation.subrepresentation δ S V hV hinv` takes a Hilbert representation `δ` of a
topological group `H`, a subgroup `S`, a complex subspace `V` of `δ.Space`, a proof `hV` that
`V` is closed and a proof `hinv` that `δ(g)` maps `V` into itself for `g ∈ S`. It is the Hilbert
representation of `S` on `V`, with the norm of `δ.Space`, in which `g` acts by the restriction
`δ(g)|_V` (Mathlib's `ContinuousLinearMap.restrict`). `V` is complete because it is closed in a
complete space, and the action map `S × V → V` is continuous because `δ` is jointly continuous.
The predicates below apply it with `S = H⁰`, the identity component.

## Limits of discrete series

Fix `R` and a Lie subalgebra `𝔥` of `𝔤`. Forms on `𝔥` are `ℝ`-linear maps `𝔥 → ℂ`.

`R.compactPartInclusion 𝔥 : (𝔥 ⊓ 𝔨) →ₗ[ℝ] 𝔥` (module `…RealReductive.DiscreteSeriesParameter`)
is the inclusion. The predicate
`IsInfinitesimalCharacterOfParameter` takes its forms on `𝔟 = 𝔥 ⊓ 𝔨` (so that it also serves
elliptic Cartan subalgebras with a split central part). Composing with this inclusion restricts
forms on `𝔥` to `𝔥 ⊓ 𝔨`. When `𝔥 ⊆ 𝔨`, as for a compact Cartan subalgebra, the inclusion is a
bijection and the restriction loses nothing.

`R.IsNondegenerateParameter 𝔥 λ Δ` says that `⟨λ, α⟩ ≠ 0` for every compact root `α` that is
simple in `Δ` (Knapp 1986, Theorem 12.26 (b), printed p. 460).

`R.IsLimitOfDiscreteSeries 𝔥 λ Δ δ`, for a Hilbert representation `δ` of `G`, holds when

1. `𝔥` is a compact Cartan subalgebra, `λ` is a Harish-Chandra parameter, `Δ` is a positive
   system and `λ` is dominant for `Δ`;
2. there is an analytically integral form `μ` on `𝔥`, dominant for `Δ`, with `λ + μ` regular;
3. there are a measurable structure on `⁰G` that is its Borel structure, a measure `m` on `⁰G`
   and a Hilbert representation `π` of `G` with `IsDiscreteSeriesOfParameter 𝔥 (λ + μ) m π`
   (which makes `m` a Haar measure);
4. there is a finite-dimensional irreducible Hilbert representation `F` of `G`;
5. there is `χ : Z(𝔤_ℂ) → ℂ` with
   `IsInfinitesimalCharacterOfParameter 𝔥 Δ' λ' 0 χ`, where `λ'` and the set `Δ'` are `λ` and
   the forms of `Δ` restricted to `𝔥 ⊓ 𝔨`, and the form on the split component is `0`;
6. there are Harish-Chandra modules of `δ`, `π` and `F`: for each of them, a representation of
   `K` and a morphism of complex Lie algebras `𝔤_ℂ → End(harishChandraSpace)` on the
   `harishChandraSpace` of its `toFrechet`, satisfying `IsHarishChandraModuleOf`;
7. the module of `F` has a vector `f ≠ 0` such that `1 ⊗ X` acts on `f` by `−μ(X)` for
   `X ∈ 𝔥` and every element of the root space of `−α` acts by `0` for `α ∈ Δ` (a lowest
   weight vector of weight `−μ`);
8. `IsTensoringImage` holds for the modules of `δ`, `π`, `F` and `χ`: some injective linear map
   from the module of `δ` into the tensor product of the modules of `π` and `F` intertwines the
   actions of `K` and of `𝔤_ℂ` (diagonal on the tensor product) and has as range the
   generalized eigenspace of `χ` for `Z(𝔤_ℂ)`.

In Knapp's notation, `δ` is the limit of discrete series `π(λ, Δ⁺)`, and its Harish-Chandra
module is `ψ_{λ+μ}^{λ}(π_{λ+μ})` (Knapp writes `ψ_λ^{λ+μ}`). This is the tensoring functor of
§X.9, printed p. 378, applied to the discrete series of parameter `λ + μ` and to the
irreducible finite-dimensional representation `F_{−μ}` of lowest weight `−μ`. The measurable
structure on `⁰G` is quantified because the module fixes none. The Harish-Chandra modules are
quantified because their existence is a separate statement. `IsHarishChandraModuleOf` ties
them to the given representations: `K` acts by the restriction and `𝔤_ℂ` by the derivative.
They are not arbitrary pairs of actions satisfying `IsGKModule`. The condition depends only on
the Harish-Chandra module of `δ`, so it constrains `δ` only up to infinitesimal equivalence,
which is how Knapp defines `π(λ, Δ⁺)`.

The predicate does not require `λ` to be singular, so it also covers regular `λ`. Knapp calls
`π(λ, Δ⁺)` a limit of discrete series only for singular `λ`. For regular `λ` he notes that
`π(λ, Δ⁺)` is, up to infinitesimal equivalence, the discrete series `π_λ` (printed p. 460).
Including that case follows the D7.2 item of the design note.

The predicate is defined for every `R` but is intended for connected groups, as in Knapp's
§XII.7: the predicates of the next section apply it to the identity component
`R.identityComponent`. For a disconnected group, `IsDiscreteSeriesOfParameter` in condition 3 sums
only over the Weyl group of the identity component and does not classify the discrete series
(module `…RealReductive.DiscreteSeriesParameter`), and the module does not use the predicate
there.

## Nondegenerate limits and fine limits of a possibly disconnected group

Now let `R : RealReductiveGroup 𝔸 H` be a real reductive group with identity component
`H⁰ = Subgroup.connectedComponentOfOne H` and its structure `R.identityComponent`. The
predicates are used for the zero Levi group `H = M` of a cuspidal parabolic pair.

`R.IsNondegenerateLimitSubspace δ V`, for a Hilbert representation `δ` of `H` and a subspace `V`
of its space, says that `V` is closed and `H⁰`-invariant, and that the restriction of `δ` to
`H⁰` on `V` (`subrepresentation`) satisfies `R.identityComponent.IsLimitOfDiscreteSeries 𝔥 λ Δ`
and `R.identityComponent.IsNondegenerateParameter 𝔥 λ Δ` for some `𝔥`, `λ` and `Δ` of
`R.identityComponent`.

`R.IsNondegenerateLimit δ` says that `δ` is irreducible and that its space is the internal
direct sum (`DirectSum.IsInternal`) of finitely many subspaces `V_1, …, V_n`, each satisfying
`IsNondegenerateLimitSubspace`. The decomposition into closed `H⁰`-invariant subspaces is a
condition of the definition, not a consequence of a theorem used here. The limits on the
summands follow Knapp 1986, §XII.7 and Theorem 12.26, for the connected group. The finite-sum
form is motivated by Borel–Wallach 2000, Lemma II.5.5 and its proof, printed p. 42. There an
irreducible admissible module of a group `L`, restricted to an open normal subgroup `L'`, is a
finite direct sum of irreducible admissible `L'`-modules, the `L`-translates of one of them.

`R.IsFineLimit δ` says that `δ` is a nondegenerate limit and that some nonzero subspace `V` with
data `(𝔥, λ, Δ)` as in `IsNondegenerateLimitSubspace` satisfies: no root `α` of `𝔥` with
`⟨λ, α⟩ = 0` has its reflection realized by an element of `H`
(`R.identityComponent.IsRealizedReflection R 𝔥 α` fails). The reflection is tested in the
whole group `H`, through the conjugation action on `𝔸`, and not only in `H⁰`. This is the
nondegeneracy condition of Knapp–Zuckerman 1982, Part II, §12, printed p. 473, with the Weyl
group `W(B : H) = N_H(B)/Z_H(B)` of Part I, §1, printed p. 394. The subspace `V` need not be one
of the summands chosen for `IsNondegenerateLimit`.

## Example: `GL₂(ℝ)` at `λ = 0` (not proved here)

This example illustrates the distinction between nondegenerate limits and fine limits in
item S6.2 (a) of the design note: the representation below is a nondegenerate limit but not a
fine limit. The module proves none of its claims.

Let `G = GL₂(ℝ)` and `H = {g ∈ G : |det g| = 1}`, the group `⁰G`. `H` has two components, and
its identity component is `H⁰ = SL₂(ℝ)`. Let `π = Ind_B^G(sgn ⊗ 1)` be the odd principal series
of `G` at exponent zero, and `δ = π|_H`. Since `SL₂(ℝ) B = G`, restricting functions to
`SL₂(ℝ)` identifies `δ|_{H⁰}` with Knapp's principal series `𝒫^{−,0}` of `SL₂(ℝ)`. That series
is the direct sum `𝒟₁⁺ ⊕ 𝒟₁⁻` of the two limits of discrete series (Knapp 1986, §II.5, item
(4) and Proposition 2.7, printed p. 36).

- Nondegenerate data. `𝔥 = 𝔰𝔬(2)` is a compact Cartan subalgebra of `𝔰𝔩₂(ℝ)`. Its two roots
  `±α` are noncompact, so `IsNondegenerateParameter 𝔥 0 Δ` holds for both positive systems
  `Δ = {α}` and `Δ = {−α}`. Knapp's prototype for §XII.7 (printed p. 460) is this group, where
  the tensoring functor carries `𝒟_n^±` (`n ≥ 2`) to `𝒟₁^±`. So `𝒟₁⁺` and `𝒟₁⁻` are the limits
  `π(0, Δ)` for the two positive systems.
- Irreducibility. The `K`-types of `𝒟₁⁺` are `e^{ikθ}` with `k ≥ 1` odd, and those of `𝒟₁⁻`
  have `k ≤ −1` odd. Conjugation by `w = diag(1, −1) ∈ H` sends the rotation `k_θ` to `k_{−θ}`.
  So `δ(w)` exchanges the two summands. A closed `H`-invariant subspace is `H⁰`-invariant, so it
  is `0`, one summand or everything, because the summands are irreducible and inequivalent.
  A single summand is not `δ(w)`-invariant, so `δ` is irreducible. Thus `δ`
  satisfies `IsNondegenerateLimit` with the summands `𝒟₁⁺` and `𝒟₁⁻`.
- Not fine. `w` normalizes `SO(2)` and acts on `𝔥` by `−1`, which is the reflection `s_α`. Every
  root is orthogonal to `λ = 0`. Any data of a constituent of `δ|_{H⁰}` have `λ = 0`, the only
  parameter with the infinitesimal character of `δ`. Their compact Cartan subalgebra is
  `𝔰𝔬(2)` itself, the only Cartan subalgebra contained in `𝔨 = 𝔰𝔬(2)`. So `w` realizes the
  reflection of a root orthogonal to `λ` in `H`, and `IsFineLimit δ` fails. In the design note, `δ` is therefore basic data for the
  parabolic pair `P = G`, but not fine data. The fine presentation of `π` comes from the Borel
  subgroup `B`.

## Mathematical content (not proved here)

The following facts motivate the definitions; the module proves none of them.

- Scope. Knapp sets up the construction (§XII.7, printed p. 460) and proves Theorem 12.26
  (printed p. 460) for a linear connected reductive group `G` with `rank G = rank K` whose
  complexification is simply connected. For such a group `ρ` is analytically integral, so
  Knapp's integral forms `λ` are exactly the forms with `λ − ρ` analytically integral, as in
  the Harish-Chandra parameters used here. Remark (2), printed p. 461, drops the condition on
  the complexification. A linear connected reductive `G` with `rank G = rank K` is covered by a
  group `G̃` whose complexification is simply connected. The `π(λ, Δ⁺)` of `G̃` that descend to
  `G` are those with `λ + ρ` analytically integral. This is the same as `λ − ρ` analytically
  integral, since `2ρ` is a sum of roots. Corollary 12.27, printed p. 461, is stated for this
  general `G`. The items below that cite (12.59) or Theorem 12.26 keep to the setting of
  Theorem 12.26, a restriction chosen for this exposition. The predicate takes a linear real
  reductive group and requires a compact Cartan subalgebra. Its intended application is to the
  identity component. The simply connected complexification hypothesis applies to Knapp's
  initial construction and Theorem 12.26. For groups outside Knapp's setting the module
  asserts neither the existence of the data nor the properties below.
- For `𝔥`, `λ`, `Δ` as above, take a form `μ` (Knapp suggests `μ = ρ`), a discrete series
  `π_{λ+μ}` and a representation `F_{−μ}`. The class of `ψ_{λ+μ}^{λ}(π_{λ+μ})` does not depend
  on the choice of `μ` (Knapp 1986, (12.59), printed p. 460).
- For nondegenerate data in the setting of Theorem 12.26, the Harish-Chandra module of `δ` is
  nonzero and irreducible (Knapp 1986, Theorem 12.26 (a), (b), printed p. 460). For a linear
  connected reductive `G` with `rank G = rank K` and `λ + ρ` analytically integral, its
  infinitesimal-equivalence class contains an irreducible tempered unitary representation
  (Corollary 12.27, printed p. 461). `δ` itself need not be unitary in its given norm; the
  predicates constrain only its infinitesimal class.
- For regular `λ`, one may take `μ = 0` and `F` trivial; the tensoring functor is then the
  identity on the discrete series of parameter `λ`, so by (12.59) `δ` is infinitesimally
  equivalent to that discrete series.
- A compact root `α` has its reflection in the Weyl group of `K ∩ H⁰`, which is realized in
  `H⁰ ⊆ H` (Knapp 1986, Chapter IX, printed p. 310). So the fineness test is stronger than
  `IsNondegenerateParameter`: data passing it have no compact root `α` with `⟨λ, α⟩ = 0`.
  For regular `λ` the test is empty, since no root is orthogonal to `λ`.
- The constituents of `δ|_{H⁰}` for an irreducible admissible `δ` are `H`-conjugate
  (Borel–Wallach 2000, proof of Lemma II.5.5, printed p. 42: the module is the sum of the
  translates of one irreducible `H⁰`-submodule), so the fineness test does not depend on the
  constituent chosen.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §X.9, printed pp. 374–383 (the tensoring functor, `ψ` on
  p. 378); §XII.7, printed p. 460 (limits of discrete series, (12.59) and Theorem 12.26);
  Remark (2) and Corollary 12.27, printed p. 461; Chapter IX, printed p. 310; §II.5, item (4)
  and Proposition 2.7, printed p. 36 (`𝒫^{−,0} ≅ 𝒟₁⁺ ⊕ 𝒟₁⁻` for `SL₂(ℝ)`).
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., AMS, 2000: II.5.4–5.5, printed pp. 41–42.
- A. W. Knapp and G. J. Zuckerman, *Classification of irreducible tempered representations of
  semisimple groups*, Part I, Ann. of Math. (2) 116 (1982), 389–455 (source
  `knapp-zuckerman-1982-tempered-classification-part-i`, the Part I PDF of the folder
  `knapp-zuckerman-1982-tempered-classification`): §1, printed p. 394 (the Weyl group
  `W(B : G)`).
- A. W. Knapp and G. J. Zuckerman, *Classification of irreducible tempered representations of
  semisimple groups*, Part II, Ann. of Math. (2) 116 (1982), 457–501 (source
  `knapp-zuckerman-1982-tempered-classification-part-ii`, the Part II PDF of the same folder):
  §12, printed p. 473 (nondegenerate data).
