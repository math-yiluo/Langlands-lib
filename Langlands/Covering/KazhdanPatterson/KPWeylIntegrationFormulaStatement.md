# The Weyl integration formula on the Kazhdan–Patterson covers

The module `Langlands.Covering.KazhdanPatterson.KPWeylIntegrationFormulaStatement` states
`KPWeylIntegrationFormulaStatement`, the Weyl integration formula on the Kazhdan–Patterson cover
`G̃` of `GL_r(F)` in the form in which Y. Z. Flicker and D. A. Kazhdan use it, *Metaplectic
correspondence*, Publ. Math. IHÉS 64 (1986), 53–110, formula (14.1) (p. 73) and its application
in §15 (pp. 73–74). The formula integrates over `G̃` a product `χ f` of a genuine
conjugation-invariant function `χ` (in the application, the character of a genuine
representation) and an anti-genuine function `f`, and writes the integral as a sum over the
conjugacy classes of maximal tori `T` of `GL_r(F)` of integrals over their preimages `T̃` in `G̃`.
Only the good elements of `T̃` contribute. The module does not prove the statement. Its
declaration is in the namespace `Langlands.KazhdanPatterson`.

## The data

- `F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`), `n` is positive
  (`NeZero n`), `F` contains a primitive `n`-th root of unity (`hζ`), `n` is nonzero in `F`
  (`hn`), and `hA` records that every element of `μ_n(F)` has order dividing `n`.
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse; `r` is
  positive and `c` is an integer, the twisting parameter.
- `hc` says that the kernel of the projection `typeASteinbergProjection r F` from the Steinberg
  group to `GL_r(F)` is central, and `ψ` is a coefficient map on that kernel taking the value
  `H⁻¹ x y` on every Steinberg defect `typeASteinbergDefect α x y`.
- `G = (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)` is the factor
  set of the Kazhdan–Patterson cover with twist `c`, the same cover as in
  `KPKazhdanDensityStatement`. Its extension `G.Extension` is the cover `G̃` of `GL_r(F)` by
  `μ_n(F)`, with projection `projection G` and inclusion `inl G` of `μ_n(F)`.
- `D : LocalSplitData (projection G)` supplies the topology of `G̃`, making it a Hausdorff,
  locally compact, totally disconnected topological group; `G̃` carries its Borel σ-algebra, and
  the coset spaces `LeftQuotient Z = Z \ G̃` of its subgroups carry the Borel σ-algebras of their
  quotient topologies (`BaseChange.leftQuotientMeasurableSpace`).
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)` is an injective character of `μ_n(F)`.
- `μ` is a Haar measure on `G̃`.
- `S` is a set of maximal tori of `GL_r(F)` containing exactly one torus from each
  `GL_r(F)`-conjugacy class (`BaseChange.WeylTorus.IsRepresentativeSet`). A `WeylTorus F r` is
  the group of rational points of a maximal torus, given as the centralizer of a regular
  semisimple element.
- For `T ∈ S`, `T̃ = T.val.comap (projection G)` is the preimage of `T` in `G̃` (the local
  `lift T` of the statement), and `μT T` is a Haar measure on `T̃`.

An element `t ∈ T̃` is *good regular* (`IsGoodRegular t`) when `projection G t` is regular
semisimple (`JacquetLanglands.IsRegularSemisimple`: separable characteristic polynomial) and `t`
is good (`IsGoodCoverElement (projection G) t`, from `KPKazhdanDensityStatement`). Since
`projection G t` lies in `T` and is regular semisimple, its centralizer in `GL_r(F)` is `T`, so
the centralizer of a good regular `t` in `G̃` is exactly `T̃`.

## The statement

Under these hypotheses `KPWeylIntegrationFormulaStatement` asserts that there are measures
`μC T t` on the centralizers `twistedCentralizer (MonoidHom.id G̃) t` and measures `ν T t` on
their coset spaces such that the following hold.

1. **Measures.** For every `T ∈ S` and every good regular `t ∈ T̃`, `μC T t` is a Haar measure
   that is right invariant, it is the measure `μT T` on the same subgroup `T̃` (the two
   pushforwards to `G̃` agree), and `ν T t` is compatible with `μ` and `μC T t`
   (`QuotientIntegration.IsCompatible`: nonzero, regular, right invariant, and satisfying the
   Weil integration formula).
2. **The formula.** For all functions `χ f : G̃ → ℂ` such that `χ` is genuine
   (`χ(inl G a * g) = ε(a) χ(g)`) and invariant under conjugation (`χ(x⁻¹ g x) = χ(g)`), `f` is
   anti-genuine (`f(inl G a * g) = ε(a)⁻¹ f(g)`), and `g ↦ χ(g) f(g)` is integrable for `μ`:
   - for every `T ∈ S` and `μT T`-almost every good regular `t ∈ T̃`, the function
     `x ↦ χ(x⁻¹ t x) f(x⁻¹ t x)` on `LeftQuotient (twistedCentralizer (MonoidHom.id G̃) t)` is
     integrable for `ν T t`;
   - with `integrand T t = |D(t)| / |W(T)| · O(t, χ f)` for good regular `t` and `0` otherwise,
     where `|D(t)| / |W(T)|` is `WeylTorus.integrationWeight T` at `projection G t` (the
     normalized absolute value of the Weyl discriminant divided by the order of the rational
     Weyl group of `T`) and `O(t, χ f) = orbitalIntegral t (ν T t) (χ f)`, each `integrand T` is
     integrable for `μT T`;
   - the `L¹` norms `∫ ‖integrand T t‖ dμT T(t)` are summable over `T ∈ S`;
   - `∫ χ(g) f(g) dμ(g) = ∑' T ∈ S, ∫ integrand T t dμT T(t)`.

## Relation to Flicker and Kazhdan

Flicker and Kazhdan write (14.1) for the elliptic set modulo the centre:
`⟨χ_π, f̃⟩ = ∫_{G̃_e/Z̃} χ_π(g) f̃(g) dg = ∑_T [W(T)]⁻¹ ∫_{T̃_e/Z̃} Δ(t) χ_π(t) F(t, f̃) dt`, the sum
over the conjugacy classes of elliptic tori, with `F(t, f̃)` the orbital integral. In §15 they
apply the Weyl integration formula on all of `G̃`, without a central character, to compute
`tr π(f̃) = ∫ χ_π(x) f̃(x) dx` for regular functions `f̃`; this is the form stated here. The
statement uses the weights and measure conventions of the Library's formula for `GL_r(F)`:
`|D(t)| / |W(T)|` times the orbital integral `∫ h(x⁻¹ t x) dν(x)` without further
normalization, in place of Flicker and Kazhdan's `Δ(t)` and `F(t, f̃)`. The statement
does not restrict `χ` to characters: any genuine conjugation-invariant `χ` with `χ f` integrable
is allowed.

## Why the formula holds

The statement follows from the Weyl integration formula for `GL_r(F)`, which the Library proves
as `BaseChange.weylIntegrationFormula` (the statement `BaseChange.WeylIntegrationFormulaStatement`,
after Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en caractéristique
non nulle*, 2011, II.2.10). The function `h = χ f` satisfies
`h(inl G a * g) = ε(a) ε(a)⁻¹ h(g) = h(g)`, so it is the pullback of a function `h̄` on `GL_r(F)`,
and `∫ h dμ = ∫ h̄ d(p_*μ)` with `p = projection G`, where `p_*μ` is a Haar measure on `GL_r(F)`.
Likewise `p_*(μT T)` is a Haar measure on `T`, the coset space of `T̃` in `G̃` is the coset space of
`T` in `GL_r(F)`, and a quotient measure compatible with `μ` and `μT T` is the quotient measure
compatible with `p_*μ` and `p_*(μT T)`. At a good regular `t` the orbital integral of `h` over
`T̃ \ G̃` is the orbital integral of `h̄` at `p t` over `T \ GL_r(F)`. At a regular `t ∈ T̃` that is
not good there is `x ∈ G̃` with `x⁻¹ t x = inl G a * t` for some `a ≠ 1`, so
`χ(t) = ε(a) χ(t)`, and `χ(t) = 0` because `ε` is injective; then `h` vanishes on the conjugacy
class of `t`, and setting the integrand to `0` there loses nothing. The finite central extension
`G̃` and the groups `T̃` are unimodular (the pushforward of a Haar measure along `p` is invariant
under the automorphisms that conjugation induces), so the measures in condition 1 exist.

## Notes on the formulation

- **Measures.** The statement fixes `μ` and the `μT T` and asserts the existence of compatible
  centralizer and quotient measures; for a good regular `t`, compatibility with `μ` and `μT T`
  determines `ν T t`. For elements that are not good regular, `μC T t` and `ν T t` are
  unconstrained and play no role.
- **Integrability.** Only `χ f` is assumed integrable; no measurability or integrability is
  assumed of `χ` or `f` separately.
- **Not every invariant function.** For an arbitrary `μ_n(F)`-invariant function on `G̃`, the
  elements of `T̃` that are not good may contribute, so the statement is restricted to products
  `χ f` of a genuine invariant function and an anti-genuine function, the case Flicker and
  Kazhdan use.
- **The cover.** The cover is fixed by `H`, `ψ`, `c` and `D` as in the other local statements of
  the Kazhdan–Patterson modules.
