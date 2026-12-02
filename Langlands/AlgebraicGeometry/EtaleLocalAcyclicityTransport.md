# Transport of relative local acyclicity

The module `Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport` states six properties of
the local acyclicity of a morphism relative to an abelian étale sheaf,
`AlgebraicGeometry.Etale.IsLocallyAcyclicAtRelative` of the weil-conjectures package. It states
propositions and proves nothing.

## The notion

Let `f : X ⟶ S` be a morphism of schemes, `x : Spec Ω ⟶ X` a geometric point (`Ω` algebraically
closed) and `G` an abelian sheaf on the small étale site of `X`. Write `X_(x)` for the strict
henselization of `X` at `x` (`Scheme.strictHenselizationScheme x`), `S_(s)` for that of `S` at
`s = x ≫ f`, and `X_(x) ⟶ S_(s)` for the pointed map between them
(`Etale.localAcyclicityStrictMap f x`). For a geometric point `t : Spec Ω' ⟶ S_(s)` the variety
of vanishing cycles is `X_(x) ×_{S_(s)} t` (`Etale.localAcyclicityFiber f x t`).
`IsLocallyAcyclicAtRelative f x G` says that for every such `t`

- the canonical map from the stalk `G_x` to the sections over `X_(x) ×_{S_(s)} t` of the
  pullback of `G` (`Etale.localAcyclicityAlpha f x t G`) is an isomorphism, and
- the cohomology of that pullback vanishes in every positive degree.

This is the condition of the Stacks Project, Definition 59.93.1 (Tag 0GJP), at one geometric
point and for one sheaf. Section 59.93 of the Stacks Project contains this definition and the
local acyclicity of smooth morphisms (Proposition 59.93.2); the six properties below are not
stated there. They are standard consequences of the definition, derived as explained in each
item.

## Statements

All six are `Prop`-valued definitions in the namespace `Langlands.AlgebraicGeometry`, with
schemes in universe `u` and sheaves valued in `AddCommGrpCat.{u + 1}`. `Etale.upperStar` and
`Etale.lowerStar` are the inverse and direct image functors of abelian étale sheaves.

| Declaration | Statement |
| --- | --- |
| `LocallyAcyclicRetractStatement` | if `i : G ⟶ G'` and `r : G' ⟶ G` satisfy `i ≫ r = 𝟙 G` and `f` is locally acyclic relative to `G'` at `x`, then `f` is locally acyclic relative to `G` at `x` |
| `LocallyAcyclicSourceOpenImmersionStatement` | for an open immersion `j : V ⟶ X`, a geometric point `x` of `V` and a sheaf `G` on `X`: `j ≫ f` is locally acyclic relative to `j^* G` at `x` if and only if `f` is locally acyclic relative to `G` at `x ≫ j` |
| `LocallyAcyclicTargetOpenImmersionStatement` | for `f : X ⟶ S'` and an open immersion `j : S' ⟶ S`: `f ≫ j` is locally acyclic relative to `G` at `x` if and only if `f` is |
| `LocallyAcyclicFiniteDirectImageStatement` | for a finite morphism `π : Z ⟶ X` and a sheaf `H` on `Z`: if `π ≫ f` is locally acyclic relative to `H` at every geometric point `z : Spec Ω ⟶ Z` with `z ≫ π = x`, then `f` is locally acyclic relative to `π_* H` at `x` |
| `LocallyAcyclicUniversalHomeomorphismStatement` | for a universal homeomorphism `ρ : Z ⟶ W`, `h : W ⟶ S`, a geometric point `z` of `Z` and a sheaf `G` on `W`: `ρ ≫ h` is locally acyclic relative to `ρ^* G` at `z` if and only if `h` is locally acyclic relative to `G` at `z ≫ ρ` |
| `LocallyAcyclicVanishingCyclesComparisonStatement` | if the stalks of `G` and `G'` at `x` are zero and, for every geometric point `t` of `S_(s)`, the pullbacks of `G` and `G'` to `X_(x) ×_{S_(s)} t` are isomorphic, then `f` is locally acyclic relative to `G` at `x` if and only if it is relative to `G'` |

## Why they hold

- **Retracts.** The two conditions are natural in `G`: the canonical map
  `localAcyclicityAlpha` is natural, and so are the pullback and its cohomology. A retract of an
  isomorphism is an isomorphism, and a retract of a zero object is zero.
- **Open immersions of the source.** An étale neighbourhood of `x` in `V` is an étale
  neighbourhood of `x ≫ j` in `X`, and every étale neighbourhood of `x ≫ j` in `X` has one inside
  `V`, so the strict henselizations `V_(x)` and `X_(x ≫ j)` are isomorphic, compatibly with the
  maps to `S_(s)` and with the restrictions of `j^* G` and `G`. The varieties of vanishing cycles,
  the canonical maps and the cohomology groups of the two sides correspond.
- **Open immersions of the target.** In the same way the strict henselizations of `S'` at
  `x ≫ f` and of `S` at `x ≫ f ≫ j` are isomorphic, compatibly with the maps from `X_(x)`.
- **Finite direct images.** For finite `π`, the base change `Z ×_X X_(x)` is finite over the
  strictly henselian local scheme `X_(x)`, hence the disjoint union of the strict henselizations
  `Z_(z)` at the finitely many geometric points `z` of `Z` above `x` (as in the proof of Stacks
  Project, Proposition 59.55.2, Tag 03QP, which uses Lemma 59.32.5, Tag 03QJ). The direct image
  along a finite morphism commutes with base change (Lemma 59.55.3, Tag 0959) and has no higher
  direct images, and its stalk at `x` is the direct sum of the stalks of `H` at these `z`
  (Proposition 59.55.2, Tag 03QP). So the condition for `π_* H` at `x` is the direct sum over
  the `z` of the conditions for `H` at `z`, on the varieties of vanishing cycles
  `Z_(z) ×_{S_(s)} t`. When no geometric point of `Z` lies above `x`, both the stalk of `π_* H`
  at `x` and its restrictions to the varieties of vanishing cycles at `x` are zero.
- **Universal homeomorphisms.** The inverse image along a universal homeomorphism is an
  equivalence of étale sites (topological invariance of the étale site, Stacks Project,
  Section 59.45, Tag 04DY, Theorem 59.45.2, Tag 04DZ). Consequently `Z_(z)` is the base change
  of `W_(z ≫ ρ)` along `ρ`, the induced map of varieties of vanishing cycles is a universal
  homeomorphism, and the stalks, sections and cohomology of `G` and of `ρ^* G` on the two
  varieties agree.
- **Comparison on the varieties of vanishing cycles.** When the stalk at `x` is zero, the
  canonical map is an isomorphism exactly when the sections of the pullback over the variety of
  vanishing cycles are zero, so the condition says that the pullback to every variety of
  vanishing cycles at `x` has zero cohomology in every degree, including degree `0`. This
  depends only on the isomorphism class of that pullback.

## Use

These are the reductions in the proof of the local acyclicity of the extension by zero of an
Artin–Schreier sheaf `Lψ(xy)` on `𝔸¹ × 𝔸¹` across the line at infinity of one factor. Katz and
Laumon write that proof in terms of base change morphisms (N. Katz and G. Laumon,
*Transformation de Fourier et majoration de sommes exponentielles*, Publ. Math. IHÉS 62 (1985),
proof of Théorème (2.4.1), pp. 156–159, and Remarque (2.4.3)): a translation in the other
coordinate reduces the points where that coordinate vanishes to the others; near infinity the
sheaf is a direct factor of the direct image of the constant sheaf along a finite Artin–Schreier
covering (Lemme (2.4.2)); and this covering maps to the base through a radicial surjective
morphism followed by a smooth morphism.

## Sources

- The Stacks Project, Chapter 59, Étale Cohomology (literature ID
  `stacks-etale-cohomology-local-acyclicity-finite-topological-invariance-2026-12-01`): Section
  59.93 (Tag 0GJM) with the map (59.93.0.1), Definition 59.93.1 (Tag 0GJP) and Proposition
  59.93.2 (Tag 0GJQ); Section 59.55 (Tag 03QN) with Proposition 59.55.2 (Tag 03QP) and Lemma
  59.55.3 (Tag 0959); Section 59.45 (Tag 04DY) with Theorem 59.45.2 (Tag 04DZ).
- N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*,
  Publ. Math. IHÉS 62 (1985) (literature ID `katz-laumon-1985-fourier-sommes-exponentielles`):
  Appendice (2.4), Théorème (2.4.1) with its proof, Lemme (2.4.2) and Remarque (2.4.3), on the
  pages headed 156–159.
