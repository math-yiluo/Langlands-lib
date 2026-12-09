# Passage from `G` to `⁰G`: representations, test functions and traces

The module `Langlands.Representation.RealReductive.CompactCentreTraceTransfer` (namespace
`Langlands.RealReductive`) defines the restriction `HilbertRepresentation.restrict π H` of a
Hilbert representation to a subgroup and states, and does not prove,
`CompactCentreTraceTransferStatement`. For a linear real reductive group of inner type the
statement passes from `G` to the group `⁰G`, which has compact centre: representations of `G`
on which the split component `A_G` acts by a fixed character correspond to representations
of `⁰G`, test functions in `C_c^∞(G, χ)` correspond to test functions in `C_c^∞(⁰G)`, and the
traces over `⁰G` agree. A theorem whose source covers groups of inner type with compact centre
can then be transported from `⁰G` to `C_c^∞(G, χ)`.

The objects used are those of the Library, unchanged: `RealReductiveGroup`,
`R.IsInnerType` (module `Langlands.Representation.RealReductive.InnerType`), `R.zeroGroup`,
`R.splitComponent` and `TestFunction R χ` (module
`Langlands.Representation.RealReductive.SplitComponent`), the real reductive structure
`R.zeroReductive hR : RealReductiveGroup 𝔸 R.zeroGroup` on `⁰G` (module
`Langlands.Representation.RealReductive.ZeroReductive`), `HilbertRepresentation` with
`IsEquivalent`, `IsIrreducible` and `IsUnitary` (module
`Langlands.Representation.RealReductive.Representation`), `Langlands.Archimedean.IsAdmissible`
(module `Langlands.Representation.Archimedean.SmoothVectors`) and `HasTraceOn` (module
`Langlands.Representation.RealReductive.IntegratedOperator`).

## The restriction to a subgroup

`HilbertRepresentation.restrict π H`, for `π : HilbertRepresentation G` and `H : Subgroup G`,
is the Hilbert representation of `H` on the same Hilbert space `π.Space` with action
`π.action.comp H.subtype`: the element `h ∈ H` acts by `π(h)`. The joint continuity of
`H × V → V` is that of `π` composed with the continuous inclusion `H × V → G × V`. The
`simp` lemma `HilbertRepresentation.restrict_action_apply` records
`(π.restrict H).action h x = π.action (h : G) x`; it holds by definition. Below, `π|⁰G` is
`π.restrict R.zeroGroup`.

## The statement

`CompactCentreTraceTransferStatement.{u, v, w}` quantifies over every ring `𝔸 : Type u` that is
a finite-dimensional real algebra with its module topology, every topological group
`G : Type v`, every `R : RealReductiveGroup 𝔸 G` with `hR : R.IsInnerType`, and every group
homomorphism `χ : R.splitComponent →* ℂˣ` such that `a ↦ (χ a : ℂ)` is continuous. Write
`R₀ = R.zeroReductive hR`; Hilbert representations are taken in the universe `w` of their
spaces. Say that `π : HilbertRepresentation G` *has `A_G`-character `χ⁻¹`* if

```
∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x
```

This is the form in which `TemperedOrbitalSeparationStatement` (module
`Langlands.Representation.RealReductive.TemperedOrbitalSeparationStatement`) asks for an
`A_G`-character; the statement writes the formula out wherever it is used. The statement is the
conjunction of four clauses.

- (o) *`⁰G` as a real reductive group.*

  ```
  R₀.IsInnerType ∧ R₀.splitComponent = ⊥ ∧ R₀.zeroGroup = ⊤ ∧
    IsCompact (Subgroup.center R.zeroGroup : Set R.zeroGroup)
  ```

  So `⁰G`, with the structure `R₀`, is again of inner type, has trivial split component and
  satisfies `⁰(⁰G) = ⁰G`, and its centre is compact. This is what makes `⁰G` a group "with
  compact centre" to which theorems stated for such groups apply, and the equality
  `R₀.zeroGroup = ⊤` identifies the integration domain of traces over `⁰(⁰G)` with `⁰G`.
- (a) *Bijection on equivalence classes, for the fixed `χ`.* Every
  `σ : HilbertRepresentation R.zeroGroup` is equivalent (`IsEquivalent`: a continuous
  complex-linear isomorphism intertwining the actions) to `π|⁰G` for some `π` with
  `A_G`-character `χ⁻¹`; and for `π`, `π'` both with `A_G`-character `χ⁻¹`,
  `π.IsEquivalent π' ↔ (π|⁰G).IsEquivalent (π'|⁰G)`. Together: restriction is a bijection
  from the equivalence classes of Hilbert representations of `G` with `A_G`-character `χ⁻¹`
  onto the equivalence classes of Hilbert representations of `⁰G`.
- (b) *Preservation.* For `π` with `A_G`-character `χ⁻¹`:
  `π.IsIrreducible ↔ (π|⁰G).IsIrreducible` (topological irreducibility);
  `IsAdmissible π.action R.maximalCompact ↔ IsAdmissible (π|⁰G).action R₀.maximalCompact`;
  and, if `π.Space` is nontrivial,
  `π.IsUnitary ↔ (π|⁰G).IsUnitary ∧ ∀ a, ‖(χ a : ℂ)‖ = 1`. So the bijection of (a) matches
  irreducible with irreducible and admissible with admissible representations, and unitary
  representations of `G` with unitary representations of `⁰G` exactly when `χ` is unitary.
- (c) *Test functions and traces.* For `f : TestFunction R χ` the restriction
  `fun h : R.zeroGroup => f.val h` lies in `TestFunction R₀ 1`; every `φ : TestFunction R₀ 1`
  is the restriction of exactly one `f : TestFunction R χ`. For `π` with `A_G`-character
  `χ⁻¹`, Borel measurable structures on `R.zeroGroup` and on `R₀.zeroGroup`, measures `μ` on
  `R.zeroGroup` and `μ₀` on `R₀.zeroGroup` with `μ₀.map Subtype.val = μ`, every
  `f : TestFunction R χ` and every `c : ℂ`:

  ```
  HasTraceOn π.action R.zeroGroup μ f.val c ↔
    HasTraceOn (π|⁰G).action R₀.zeroGroup μ₀ (fun h : R.zeroGroup => f.val h) c
  ```

  `HasTraceOn π.action H μ f c` says that the operator `x ↦ ∫_H f(h) π(h) x dμ(h)` exists
  (every integrand is integrable) and is trace class with trace `c`. The first clause of (c)
  gives the map `C_c^∞(G, χ) → C_c^∞(⁰G)`, the second its inverse, and the third the equality
  of traces. Since `R₀.zeroGroup` is a subgroup of `R.zeroGroup` whose elements are elements
  of `R.zeroGroup`, the relation `μ₀.map Subtype.val = μ` pushes `μ₀` forward along the
  inclusion `R₀.zeroGroup → R.zeroGroup`, which is a bijection by (o); a Haar measure on
  `⁰G` corresponds in this way to a Haar measure on `R₀.zeroGroup`.

On the zero Hilbert space every operator is unitary and the `A_G`-character condition holds
for every `χ`; this is why the unitarity clause of (b) asks for a nontrivial space (see the
last section).

## Conventions

`TestFunction R χ` consists of the functions with `f (a g) = χ(a) f(g)` for `a ∈ A_G`. For
`π` with `A_G`-character `χ⁻¹`, the operator-valued function `g ↦ f(g) π(g)` is then
invariant under `g ↦ a g`, so that integrating it over `⁰G = G / A_G` is meaningful; this is
why the statement pairs `TestFunction R χ` with the `A_G`-character `χ⁻¹`. Clozel–Delorme
take `π` with central character `χ` and `f` transforming by `χ⁻¹`, which is the same pairing
after replacing `χ` by `χ⁻¹`; Kottwitz (4.1) uses the convention of the Library (below).

## Sources

- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes de Lie réductifs réels*,
  C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), no. 12, 385–387
  (`clozel-delorme-1985-pseudo-coefficients`), last remark of the paper, printed p. 387: "Si
  G a un centre C non compact, mais a des représentations de carré intégrable modulo le
  centre, un théorème analogue à la partie (ii) se démontre pour des représentations de
  caractère central χ fixé; il faut alors prendre une fonction f à support compact modulo C
  et se transformant sous C selon χ⁻¹." Their `G` is a real reductive group with a
  non-compact centre `C`, and the remark fixes the central character on all of `C` and asks
  the test function to transform under `C` by its inverse; the pairing is that of
  `TestFunction` and the `A_G`-character `χ⁻¹`, after replacing `χ` by `χ⁻¹`. The centres
  differ: the statement imposes covariance only under `A_G`. For a group of inner type,
  `G = ⁰G × A_G` with `A_G` central gives `C = (C ∩ ⁰G) × A_G`, where `C ∩ ⁰G` is the centre
  of `⁰G`, compact by (o). A function of the remark lies in `TestFunction R χ` for `χ` the
  inverse of the restriction of their central character to `A_G`, and its restriction to
  `⁰G` keeps the covariance under the compact group `C ∩ ⁰G` by the restriction of the
  inverse central character. That remaining condition lives on `⁰G`; (c) does not impose it,
  since `TestFunction R₀ 1` asks for no covariance under the centre of `⁰G`. For `GL₁(ℝ)`
  and the trivial character, `C = ℝˣ` and `C ∩ ⁰G = {±1}`: a function on `⁰G = {±1}` with
  different values at `1` and `−1` lies in `TestFunction R₀ 1`, but its extension to `G` is
  not invariant under `C`. So the functions of the remark correspond under (c) to the
  functions in `TestFunction R₀ 1` that are covariant under the compact centre of `⁰G`.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665 (`kottwitz-1992-lambda-adic-simple-shimura`).
  The setting (§1, printed p. 654) is the `ℚ`-group `G` with
  `G(R) = {x ∈ D ⊗_ℚ R | x x* ∈ R^×}`, for a division algebra `D` with centre a CM field `F`
  and an involution `*` of the second kind; `A_G` is "the split component of the center of
  `G`" (§3, printed p. 658). On printed p. 660: "Let f be a smooth function on `G(𝔸)`, whose
  support is compact modulo `A_G(ℝ)⁰` and which transforms under `A_G(ℝ)⁰` by the central
  character of `ξ_ℂ`. Since `G/A_G` is anisotropic over `ℚ`, the trace formula for f is simply"
  (4.1), in which `π` runs over the automorphic representations "whose central character is
  the inverse of that of `ξ_ℂ` on `A_G(ℝ)⁰`". The anisotropy of `G/A_G` is what gives (4.1) its
  simple form; the statement uses only the pairing of a function covariant under `A_G(ℝ)⁰` by
  a character with representations having the inverse character there, which is the
  convention of `TestFunction R χ` and of the `A_G`-character `χ⁻¹`.
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988
  (`wallach-1988-real-reductive-groups-i`; PDF page = printed page + 20). 2.2.1–2.2.2,
  printed p. 48: for a real reductive group `G`, `G⁺ = {g ∈ G | Ad(g)|_𝔷 = I}`, the standard
  split component `S = exp 𝔰`, `𝔰 = 𝔭 ∩ 𝔷`, `⁰G = {g ∈ G | χ(g)² = 1 for all χ ∈ X(G)}`, and
  the Lemma: "The map `S × ⁰G⁺ → G⁺` given by `s, g ↦ sg` is a surjective Lie group
  isomorphism." A group of inner type satisfies `G = G⁺` (`InnerTypeLieCenterStatement`,
  module `Langlands.Representation.RealReductive.InnerTypeStatement`). On printed p. 49
  Wallach notes that the centre of the connected subgroup with Lie algebra `⁰𝔤` is contained
  in `K`. 2.2.3, printed p. 49, Example (1): for `GL(n, ℝ)`, `S = {a > 0}` (positive scalars)
  and `⁰G = {g | det(g)² = 1}`; this is the group of the counterexamples below for `n = 1`.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., AMS, 2000 (`borel-wallach-2000-continuous-cohomology-2nd-ed`;
  PDF page = printed page + 19). 0.3.1, printed p. 5: groups of "connected type", `Ad G`
  contained in `Ad(𝔤_ℂ)`, the inner type of the Library; 0.3.2, printed p. 5: "The group `G`
  is the direct product of its split component by `⁰G`."

## Why the statement holds

The module proves none of the clauses; the arguments below are the mathematical reasons, in
terms of Library results. The basic input is part (i) of `SplitComponentProductStatement`
(module `Langlands.Representation.RealReductive.SplitComponentProduct`, proved as
`splitComponentProduct` in `Langlands.Representation.RealReductive.SplitComponentProductProof`):
under inner type, `A_G` is central and `(m, a) ↦ m a` is an isomorphism of topological groups
`⁰G × A_G ≃ₜ* G`. The construction `zeroReductive` uses this statement.

*(o).* The Lie algebra of `R₀` is `⁰𝔤`, a complement of the central `𝔞_G =
R.lieSplitComponent` in `𝔤`. The split Lie algebra of `R₀` is `𝔭 ∩ 𝔷(⁰𝔤) = 0`, so
`R₀.splitComponent = ⊥`. A continuous homomorphism `χ : ⁰G → ℝˣ` has `|χ|` trivial on the
compact `K = R.maximalCompact` (compact by `RealReductiveGroup.isCompact_maximalCompact`,
module `Langlands.Representation.RealReductive.PolarFactors`) and on `exp(𝔭 ∩ ⁰𝔤)` (its
differential vanishes on `[𝔤, 𝔤]` and on `𝔞_G ∩ ⁰𝔤 = 0`); since `⁰G = K exp(𝔭 ∩ ⁰𝔤)` by
the Cartan decomposition (`CartanDecompositionStatement`, module
`Langlands.Representation.RealReductive.CartanDecomposition`, proved as
`cartanDecomposition`), `χ²` is trivial on `⁰G`, so `R₀.zeroGroup = ⊤`. Inner type: on
`𝔤_ℂ = ⁰𝔤_ℂ ⊕ 𝔞_{G,ℂ}` with `𝔞_G` central, `exp(ad X)` restricts on `⁰𝔤_ℂ` to `exp(ad X₀)`,
`X₀` the `⁰𝔤_ℂ`-component of `X`, and for `g ∈ ⁰G` the operator `Ad(g)` on `⁰𝔤_ℂ` is the
restriction of `Ad(g)` on `𝔤_ℂ`. Compact centre: write a central `z ∈ ⁰G` as `z = k exp X`
with `k ∈ K` and `X ∈ 𝔭 ∩ ⁰𝔤`; uniqueness of the Cartan decomposition and centrality of `z`
force `X` to be central, hence `X ∈ 𝔭 ∩ 𝔷(⁰𝔤) = 0`. So the centre of `⁰G` is a closed
subgroup of `K`, hence compact.

*(a) and (b).* Given `σ` on `⁰G`, set `π(m a) = χ(a)⁻¹ σ(m)` on the space of `σ`, through
`G ≃ ⁰G × A_G`; it is a homomorphism because `A_G` is central, jointly continuous because `χ`
is continuous and the product map is a homeomorphism, has `A_G`-character `χ⁻¹`, and
restricts to `σ` on `⁰G`. If `π` and `π'` both have `A_G`-character `χ⁻¹`, an operator
intertwining `π|⁰G` and `π'|⁰G` intertwines `π(m a) = χ(a)⁻¹ π(m)` and
`π'(m a) = χ(a)⁻¹ π'(m)`; the converse is immediate. For the same reason a closed subspace is
`G`-invariant exactly when it is `⁰G`-invariant, which gives irreducibility. Every continuous
`χ : G → ℝˣ` maps the compact `K` into `{±1}`, so `K ⊆ ⁰G`, and
`R₀.maximalCompact = R.maximalCompact.subgroupOf R.zeroGroup` is the Library theorem
`RealReductiveGroup.zeroReductive_maximalCompact`; so the spaces of intertwiners from a
finite-dimensional representation of `K` that define `IsAdmissible` are the same for `π` and
for `π|⁰G`. Unitarity: `‖π(a) x‖ = |χ(a)|⁻¹ ‖x‖` for `a ∈ A_G`. If `π` is unitary and some
`x ≠ 0`, then `|χ(a)| = 1`; conversely, if `π|⁰G` is unitary and `|χ| = 1`, then
`π(m a) = χ(a)⁻¹ π(m)` preserves inner products.

*(c).* The exponential charts of `R` are `X ↦ g exp X` (`expChart_symm_apply`, module
`Langlands.Representation.RealReductive.LieAlgebra`), and those of `R₀` are their restrictions
to `⁰𝔤` at points of `⁰G`, so the restriction of a smooth `f` is smooth. Its support on
`R₀.zeroGroup` is the compact support on `R.zeroGroup` required by `TestFunction R χ`,
carried by the homeomorphism `R₀.zeroGroup → R.zeroGroup` of (o), and the covariance condition
of `TestFunction R₀ 1` is empty because `R₀.splitComponent = ⊥`. The extension of
`φ : TestFunction R₀ 1` is `f(m a) = χ(a) φ(m)`; it is smooth because a continuous character
of the vector group `A_G` is smooth, and it is covariant because `A_G` is central. It is the
only extension, since `G = ⁰G A_G` and the covariance determines `f` on each coset `m A_G`.
The trace clause is a change of variables: the integrands `f(h) π(h) x` over `R.zeroGroup`
and over `R₀.zeroGroup` correspond under the inclusion `Subtype.val`, a homeomorphism by (o)
and so a measurable equivalence for the Borel structures, and `μ` is the pushforward of `μ₀`;
integrability, the integrated operator and hence its trace agree.

*An instance in the Library.* For the similitude group `σ.Points ℝ` of a Harris PEL datum,
with the norm-one subgroup `normOne σ` in the role of `⁰G` and the positive real scalars in
the role of `A_G`, the Library has the analogue of the test-function part of (c) for its own
type `Langlands.Shimura.KottwitzReal.TestFunction σ χ`. The module
`Langlands.Shimura.PEL.HarrisKottwitzSplitCentre` gives the function identities for the
extension `extendFromNormOne σ χ f`, the function
`g ↦ χ(scalarCentral σ (scale σ g)) · f (normalized σ g)`: reconstruction,
`TestFunction.eq_extendFromNormOne` (every such test function is `extendFromNormOne σ χ` of its
restriction to `normOne σ`, so it is determined by that restriction); restriction,
`extendFromNormOne_apply` (the extension restricts back to the given function); and
covariance, `extendFromNormOne_scalar_mul` (it transforms under positive scalars by `χ`). The
existence of a test function extending a given function is
`Langlands.Shimura.KottwitzReal.TestFunction.ofNormOne` in the module
`Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension`: given a real-linear functional `ℓ` on
`ℝ ⊗_ℚ A` with `ℓ 1 = 1`, a character `χ` of the centre with `r ↦ χ(scalarCentral σ r)`
continuous on `ℝˣ`, and a function on `normOne σ` that is smooth in the sense of
`IsSmoothOnNormOne` and has compact support, it builds the test function whose values are
those of `extendFromNormOne σ χ f`, with smoothness from `isSmoothReal_extendFromNormOne`.

## Why `χ` is fixed, why `χ` must be unitary, and why the space is nontrivial

Take `G = GL₁(ℝ) = ℝˣ`. By Wallach 2.2.3 (1), `A_G = {a > 0}` and `⁰G = {±1}`.

- *Without fixing `χ`, restriction is not injective.* The trivial representation of `ℝˣ` on
  `ℂ` and the representation `x ↦ |x|` on `ℂ` both restrict to the trivial representation of
  `⁰G = {±1}`, but they are not equivalent: a linear isomorphism of `ℂ` intertwines two
  characters only if they are equal. Their `A_G`-characters differ: the first is `χ⁻¹` for
  `χ = 1`, the second for `χ(a) = a⁻¹`. This is why (a) compares only representations with
  the same `A_G`-character `χ⁻¹`.
- *Unitarity of `π|⁰G` does not give unitarity of `π`.* For `π(x) = |x|` on `ℂ`, the
  restriction `π|⁰G` is trivial, hence unitary, while `π(2)` multiplies norms by `2`, so `π`
  is not unitary. Here `χ(a) = a⁻¹` is not unitary. This is why the unitarity clause of (b)
  has the conjunct `∀ a, ‖(χ a : ℂ)‖ = 1`.
- *The nontrivial-space hypothesis.* On the zero Hilbert space the unique representation of
  `G` has `A_G`-character `χ⁻¹` for every `χ`, and it and its restriction are unitary. For
  `χ(a) = a⁻¹` the right-hand side of the unitarity clause fails while the left-hand side
  holds, so the clause needs `Nontrivial π.Space`.

The temperedness and discrete-series conditions `IsTempered` and `IsDiscreteSeries` of the
module `Langlands.Representation.RealReductive.Tempered` ask for unitarity only on `⁰G`. Item
S6.5 of the design note `notes/representation/real-reductive-groups-design.md` describes how
the same restriction `π ↦ π|⁰G` preserves and reflects them, with no condition on `χ`.
