# The product `G = ⁰G × A_G` and the polynomial hull of `⁰G`

Module `Langlands.Representation.RealReductive.SplitComponentProduct`, namespace
`Langlands.RealReductive`. For a linear real reductive group `R : RealReductiveGroup 𝔸 G`
(module `Langlands.Representation.RealReductive.Basic`), with the standard split component
`𝔞_G = 𝔭 ∩ 𝔷(𝔤)`, `R.lieSplitComponent`, the group `A_G = exp 𝔞_G`, `R.splitComponent`, and
the group `⁰G`, `R.zeroGroup` (module `Langlands.Representation.RealReductive.SplitComponent`),
and the predicate `R.IsInnerType` (module `Langlands.Representation.RealReductive.InnerType`),
the module defines the integral weights of an element of `𝔸`, the weight characters, and the
hull `H₀` of `⁰G` cut out by polynomial equations, and states
`SplitComponentProductStatement`:

- (o′) for every `†`-stable subgroup `H` of `𝔸ˣ` cut out by polynomial equations and every
  family of pairwise commuting `†`-symmetric elements of `𝔸` acting by left multiplication
  with integral eigenvalues, the character-square hull of `H` and the family is a `†`-stable
  subgroup of `𝔸ˣ` cut out by polynomial equations that meets the exponentials of the span of
  the family only in `1`;
- (o) `𝔞_G` has a basis whose elements act on `𝔸` by left multiplication with integral
  eigenvalues, and for every such basis `H₀` is a `†`-stable subgroup of `𝔸ˣ` cut out by
  polynomial equations that meets `exp 𝔞_G` only in `1`;
- (i) under inner type, `A_G` is central and `(m, a) ↦ m a` is an isomorphism of topological
  groups `⁰G × A_G ≃ₜ* G`;
- (ii) under inner type, `⁰G` is the inverse image of `H₀` in `G`, its image is open in `H₀`,
  and that image is stable under `†`.

This module states the theorem and does not prove it. Its only proved result is
`subspaceRetraction_comp_subtype`.

Declarations:

- `weightSpace`, `IsIntegralWeight`, `subspaceRetraction`, `subspaceRetraction_comp_subtype`,
  `weightDeterminant`, `weightCharacter`, `weightSquareEquation`, `commutatorEquations`,
  `characterSquareHull`, `characterSquareEquations` (for every real algebra `𝔸`, every
  subgroup `H` of `𝔸ˣ` and every family `X`);
- `RealReductiveGroup.splitBasisFamily`, `RealReductiveGroup.IsIntegralWeightBasis`,
  `RealReductiveGroup.zeroHull`, `RealReductiveGroup.zeroHullEquations` (for a basis of `𝔞_G`
  indexed by `Fin d`);
- `SplitComponentProductStatement`.

## Sources

Wallach, *Real Reductive Groups I* (1988). §2.2.1, printed p. 48, defines the standard split
component `𝔰 = 𝔭 ∩ 𝔷` of `𝔤` and `G⁺ = {g ∈ G | Ad(g)|_𝔷 = I}`. §2.2.2, printed p. 48,
defines `X(G)` (the continuous homomorphisms `G → ℝ*`), `⁰G = {g ∈ G | χ(g)² = 1 for all
χ ∈ X(G)}` and `S = exp 𝔰`; its Lemma (proof on printed pp. 48–49) says that
`S × ⁰G⁺ → G⁺`, `(s, g) ↦ s g`, is a surjective Lie group isomorphism. §2.2.3, printed p. 49,
gives `⁰GL(n, ℝ) = {g | det(g)² = 1}` and `⁰GL(n, ℂ) = {g | |det(g)| = 1}`. §2.2.4, printed
p. 49, sets `M` equal to the set of all `g ∈ G` such that `Ad(g)` is `I` on `𝔞`, and
continues: "This is clearly an algebraic condition that is invariant under taking adjoints.
Thus M is a real reductive group." The hull `H₀` of `⁰G` here applies the same principle to
`⁰G`.

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, 2nd ed. (2000). 0.3.1, printed p. 5, considers groups of connected type
(`Ad G ⊆ Ad(𝔤_ℂ)`), the hypothesis `R.IsInnerType` of the Library. 0.3.2, printed p. 5,
defines the split component of `G` and states that, for these groups, `G` is the direct
product of its split component and `⁰G`.

Borel, *Linear Algebraic Groups*, 2nd enlarged ed. (1991), 8.5–8.7, printed pp. 114–115:
tori and split diagonalizable groups, their cocharacters (multiplicative one-parameter
subgroups) and the perfect pairing between characters and cocharacters of a torus. These
give the integral eigenvalues in (o).

The statement is S1.4 of the Library note `notes/representation/real-reductive-groups-design.md`
(§4, WP2), which also gives the route below.

## Integral weights

The definitions in this section are made for a real algebra `𝔸`, with no finiteness or
topology.

- `weightSpace X n` is the eigenspace `E_n(X) = {x ∈ 𝔸 | X x = n x}` of left multiplication
  `L_X = LinearMap.mulLeft ℝ X` for the integer eigenvalue `n`, Mathlib's
  `Module.End.eigenspace`.
- `IsIntegralWeight X` says that the `E_n(X)`, `n ∈ ℤ`, span `𝔸` (`⨆ n, E_n(X) = ⊤`). Since
  eigenspaces for distinct eigenvalues are independent, this says that `L_X` is
  diagonalizable with integer eigenvalues.
- `subspaceRetraction E` is a linear map `π : 𝔸 → E` with `π ∘ ι = id` for the inclusion
  `ι : E → 𝔸`, chosen once and for all from Mathlib's
  `LinearMap.exists_leftInverse_of_injective`; `subspaceRetraction_comp_subtype` proves
  `π ∘ ι = id`.

## Weight characters

- `weightDeterminant X n h` is the determinant of the compression `π ∘ L_h ∘ ι` of left
  multiplication by `h ∈ 𝔸` to `E_n(X)`, with `π = subspaceRetraction (E_n(X))`. It is a
  function of every `h ∈ 𝔸`, not only of the `h` commuting with `X`. Mathematically:
  `h ↦ π ∘ L_h ∘ ι` is linear, so in finite dimension its determinant is a polynomial function
  of `h`; and if `h` commutes with `X`, then `L_h` preserves `E_n(X)`, the compression is the
  restriction `L_h |_{E_n(X)}` for every retraction `π`, and the weight determinant is
  `det (L_h |_{E_n(X)})`, independent of the choice. The module does not prove these facts.
- `weightCharacter X h = ∏ᶠ n : ℤ, weightDeterminant X n h ^ n`, the character
  `χ_X(h) = ∏_n det (L_h |_{E_n(X)})^n` of the design note. The product
  is Mathlib's `finprod`, which is `1` when infinitely many factors differ from `1`. If `𝔸` is
  finite-dimensional, only finitely many `E_n(X)` are nonzero, and the determinant on a zero
  space is `1`, so the product is the finite product over the nonzero weight spaces.
- `weightSquareEquation X h = ∏ᶠ n, d_n(h)^(2 n⁺) - ∏ᶠ n, d_n(h)^(2 n⁻)`, with
  `d_n(h) = weightDeterminant X n h`, `n⁺ = n.toNat` and `n⁻ = (-n).toNat`: the equation
  `χ_X(h)² = 1` with the denominators of the negative `n` cleared. If every `d_n(h)` is
  nonzero (for instance if `h` is a unit commuting with `X`, since then `L_{h⁻¹}` inverts
  `L_h` on each `E_n(X)`), then `χ_X(h)² = P / N` for the two products `P` and `N`, and
  `χ_X(h)² = 1` if and only if `P - N = 0`.
- `commutatorEquations X` is the set of the functions `h ↦ ℓ (h X - X h)` for real linear
  functionals `ℓ` on `𝔸`. Their common zeros are the `h` commuting with `X`, and each is a
  linear function of `h`.

## Character-square hulls

For a subgroup `H` of `𝔸ˣ`, a set `E` of functions `𝔸 → ℝ` and a family `X : ι → 𝔸`:

- `characterSquareHull H X` is the set of units `u ∈ H` that commute with every `X i` and
  satisfy `χ_{X i}(u)² = 1` for every `i` (`H'_𝔞` in the design note);
- `characterSquareEquations E X` is the union of `E`, the commutation equations
  `commutatorEquations (X i)` and the cleared equations `weightSquareEquation (X i)`.

Every unit in the common zero set of `characterSquareEquations E X` commutes with every
`X i`, so there the weight determinants do not depend on the chosen retractions.

## The hull `H₀` of `⁰G`

For `R : RealReductiveGroup 𝔸 G` and a basis `b : Module.Basis (Fin d) ℝ R.lieSplitComponent`
of `𝔞_G`:

- `R.splitBasisFamily b : Fin d → 𝔸` lists the basis vectors `X_1, …, X_d` as elements of
  `𝔸`;
- `R.IsIntegralWeightBasis b` says that every `X_i` satisfies `IsIntegralWeight`;
- `R.zeroHull b = H₀` is `characterSquareHull R.hull (R.splitBasisFamily b)`, the units
  `h ∈ R.hull` commuting with every `X_i` with `χ_{X_i}(h)² = 1` for every `i`;
- `R.zeroHullEquations b` is `characterSquareEquations R.equations (R.splitBasisFamily b)`.

`R.zeroHull b` is a set of units, not a `Subgroup`; the statement asserts the subgroup
properties.

## The statement

`SplitComponentProductStatement` quantifies over every `𝔸` (a finite-dimensional real algebra
with its module topology), every topological group `G` and every `R : RealReductiveGroup 𝔸 G`,
and asserts:

(o′) With no hypothesis on `R`: let `E` be a set of functions `𝔸 → ℝ` with
`E ⊆ polynomialFunctions 𝔸`, and `H` a subgroup of `𝔸ˣ` with `u ∈ H` if and only if every
`p ∈ E` vanishes at `u`, stable under `R.dagger.units`. Let `X : Fin d → 𝔸` be a family with
`Commute (X i) (X j)` for all `i`, `j`, `R.dagger (X i) = X i` and `IsIntegralWeight (X i)` for
every `i`. Then `characterSquareEquations E X ⊆ polynomialFunctions 𝔸`; a unit `u` lies in
`characterSquareHull H X` if and only if every `p ∈ characterSquareEquations E X` vanishes at
`u`; `characterSquareHull H X` contains `1` and is closed under products, inverses and
`R.dagger.units`; and for `Y ∈ Submodule.span ℝ (Set.range X)`,
`expUnit 𝔸 Y ∈ characterSquareHull H X` implies `Y = 0`. Here
`Langlands.LinearLieGroup.expUnit 𝔸 Y` is the exponential `exp Y` as a unit of `𝔸`, for the
normed algebra structure `moduleNormedRing 𝔸`, `moduleNormedAlgebra 𝔸` of module
`Langlands.Representation.RealReductive.LieAlgebra`. For `Y ∈ R.lieAlgebra` it is
`R.toUnits (R.exp Y)` by the Library's `RealReductiveGroup.toUnits_exp`.

(o) With no hypothesis on `R`: there are `d` and a basis `b` of `R.lieSplitComponent`
indexed by `Fin d` with `R.IsIntegralWeightBasis b`. For every such `d` and `b`:
`R.zeroHullEquations b ⊆ polynomialFunctions 𝔸`; a unit `u` lies in `R.zeroHull b` if and only
if every `p ∈ R.zeroHullEquations b` vanishes at `u`; `R.zeroHull b` contains `1` and is closed
under products and inverses; it is stable under `R.dagger.units`; and for
`Y ∈ R.lieSplitComponent`, `R.toUnits (R.exp Y) ∈ R.zeroHull b` implies `Y = 0`.

(i) If `R.IsInnerType`: `R.splitComponent ≤ Subgroup.center G`, and there is
`e : (R.zeroGroup × R.splitComponent) ≃ₜ* G` with `e (m, a) = m * a` for all `m` and `a`.

(ii) If `R.IsInnerType`, then for every `d` and every basis `b` with
`R.IsIntegralWeightBasis b`: `g ∈ R.zeroGroup` if and only if `R.toUnits g ∈ R.zeroHull b`;
the preimage of `R.toUnits '' R.zeroGroup` under the inclusion of `R.zeroHull b`, with the
subspace topology from `𝔸ˣ`, is open in `R.zeroHull b`; and for every `g ∈ R.zeroGroup` there
is `g' ∈ R.zeroGroup` with `R.toUnits g' = R.dagger.units (R.toUnits g)`.

The clauses of (o) and (ii) are the fields `equations_le`, `mem_hull`, `dagger_mem_hull`,
`range_le`, `isOpen_range` and `dagger_mem_range` of `RealReductiveGroup`, written for `⁰G`
with hull `H₀` (the subgroup of `𝔸ˣ` given by (o)), equations `R.zeroHullEquations b`, the
same `†` and the restriction of `R.toUnits` to `⁰G`. The other fields, `dagger_isPositive`
and `isEmbedding`, pass from `R` to this restriction. So under `R.IsInnerType` the statement
supplies every field of a real reductive group structure on `⁰G` (Wallach §2.2.4); this module
does not construct that structure.

### Scope of the formulation

- Part (o′) is the general form of (o) in the design note: any `†`-stable subgroup `H'` of
  `𝔸ˣ` cut out by polynomial equations and any space `𝔞` of commuting `†`-symmetric elements
  with an integral weight basis, here given by the family `X` and its span. Linear
  independence of `X` is not assumed, since no clause needs it. Part (o) is the case
  `H' = R.hull`, `𝔞 = 𝔞_G`: the elements of `𝔞_G ⊆ 𝔭 ∩ 𝔷(𝔤)` commute and are fixed by `†`.
  Part (o) also asserts that an integral weight basis of `𝔞_G` exists, which (o′) does not
  assert for other `𝔞`: an arbitrary commuting `†`-symmetric family need not have integral
  weights on any basis of its span.
- The isomorphism of (i) is written `(m, a) ↦ m a` with `m ∈ ⁰G` first; Wallach writes
  `(s, g) ↦ s g` with `s ∈ S` first. Both are the same map when `A_G` is central.
- Wallach's Lemma is for `G⁺ = {g | Ad(g)|_𝔷 = I}`. Under inner type every `Ad(g)` is a
  product of `exp(ad Y)`, `Y ∈ 𝔤_ℂ`, each of which fixes the centre, so `G = G⁺`.

## Why the statement holds

The module does not prove the statement; the design note gives the following route.

(o′) For `h` commuting with `X i`, `L_h` preserves each `E_n(X i)`, so `χ_{X i}` is a character
of the centralizer of `X i` in `𝔸ˣ`, nonzero on units; the common zeros of the equations are
therefore the hull, and the hull is a subgroup. With `⟨x, y⟩ = tr L_{x† y}`, positive definite
because of `R.dagger_isPositive`, `L_{h†}` is the adjoint of `L_h`, and the `E_n(X i)` are
orthogonal because `L_{X i}` is self-adjoint (`X i` is `†`-symmetric). So `h†` commutes with
`X i`, `χ_{X i}(h†) = χ_{X i}(h)`, and the hull is `†`-stable. For `Y = Σ c_i X i`, `exp Y`
commutes with every `X i` and `χ_{X i}(exp Y) = exp tr(L_{X i} L_Y) > 0`. So
`χ_{X i}(exp Y)² = 1` for every `i` gives `tr L_{X i Y} = 0`, hence
`tr L_{Y† Y} = tr L_{Y Y} = Σ c_i tr L_{X i Y} = 0` and `Y = 0`.

(o) The operators `L_X`, `X ∈ 𝔞_G`, commute and are self-adjoint for `⟨·, ·⟩`. So the
Zariski closure `T` of
`A_G` in `𝔸ˣ` is an `ℝ`-split diagonalizable group. `T` lies in the hull, commutes with
`exp 𝔤` (which commutes with `A_G` because `𝔞_G ⊆ 𝔷(𝔤)`) and consists of `†`-symmetric
elements, so its Lie algebra lies in `𝔷(𝔤) ∩ {X | X† = X} = 𝔞_G` and equals `𝔞_G`. This Lie
algebra is spanned by the differentials of cocharacters of `T`, which act on `𝔸` with integer
eigenvalues (Borel 1991, 8.5–8.7); this gives an integral weight basis. The elements of `𝔞_G`
commute and are fixed by `†`, so the remaining clauses of (o) are (o′) for `H = R.hull`,
`E = R.equations` and the basis, with `R.toUnits (R.exp Y) = expUnit 𝔸 Y`.

(i) Under inner type `Ad(g)` fixes `𝔷(𝔤)` for every `g` (S1.7 (i) of the design note, a
separate statement), so `G = G⁺`, `A_G` is central, and
Wallach's Lemma of §2.2.2 gives the product.

(ii) Each `χ_i ∘ R.toUnits` is a continuous character of `G` (by (i) `G` centralizes `𝔞_G`), so
`⁰G` lies in the inverse image of `H₀` by the definition of `⁰G`. Conversely, if
`g = m a ∈ G` has image in `H₀`, then `χ_i(g)² = χ_i(a)²` with `a = exp b`, so `a = 1` by (o).
The image of `⁰G` is open in `H₀` because the image of `G` is open in the hull of `R`, and it
is `†`-stable because the image of `G` is (`dagger_mem_range`) and `H₀` is.

## Examples

- `GL₁(ℝ) = ℝˣ`, realized in `𝔸 = ℝ` with hull `ℝˣ` and no equations. Here `⁰G = {±1}` is not
  open in the hull, which is why `⁰G` needs the smaller hull `H₀`. With `X_1 = 1`,
  `E_1(X_1) = ℝ`, `χ_1(h) = h` and `H₀ = {±1} = ⁰G`.
- `GL_n(ℝ)` in `𝔸 = M_n(ℝ)` with `† = transpose`: `𝔞_G = ℝ · 1`, `X_1 = 1`,
  `χ_1(h) = det L_h = det(h)^n`, and `H₀ = {det(h)² = 1}` (Wallach §2.2.3).
- `GL_n(ℂ)` in `𝔸 = M_n(ℂ)` as a real algebra with `† = conjugate transpose`:
  `𝔞_G = ℝ · 1`, `X_1 = 1`, `χ_1(h) = det_ℝ L_h = |det(h)|^{2n}`, and `H₀ = {|det(h)| = 1}`
  (Wallach §2.2.3).
- The orthogonal group `G ⊆ GL₂(ℝ)` of `J = [[0, 1], [1, 0]]` (the example of §1.7 of the
  design note, also in `SplitComponent.md`), with hull `G`: `G = {d(t), J d(t) | t ∈ ℝˣ}` with
  `d(t) = diag(t, t⁻¹)`, `𝔞_G = ℝ · diag(1, -1)`, and `Ad(J) = -1` on the abelian `𝔤`, so `G`
  is not of inner type (inner automorphisms of an abelian Lie algebra are trivial). `A_G` is
  not central, every continuous character has square `1` on `G`, so `⁰G = G ⊇ A_G`, and (i)
  fails. Part (o) holds: for `X_1 = diag(1, -1)`, `E_1` and `E_{-1}` are the matrices with
  zero second and zero first row, `d(t)` acts on them with determinants `t²` and `t⁻²`, so
  `χ_1(d(t)) = t⁴` and `H₀ = {±1}`. Part (ii) fails too: `J ∈ ⁰G` does not commute with
  `X_1`, so it is not in `H₀`.

## Relation to the similitude group

`Langlands.Shimura.KottwitzReal.splitCentreContinuousEquiv :
(positiveRealScalars × normOne σ) ≃ₜ* σ.Points ℝ` (module
`Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`) is the analogue of the isomorphism of (i)
for a PEL similitude group: its forward map is `(r, g) ↦ scalarPoint σ r * g`, with the
positive real scalars in the role of `A_G` and `normOne σ` in the role of `⁰G`, the factors in
the other order. This module does not prove the identification of these groups with
`R.splitComponent` and `R.zeroGroup`.
