# The global Stone–von Neumann theorem for the adelic torus cover

The module `Langlands.Covering.KazhdanPatterson.KPAdelicStoneVonNeumannStatement` states the
global Stone–von Neumann comparison of Kazhdan and Patterson (§0.3, pp. 53–56, applied on
pp. 107–109) for the preimage `H̃_𝔸` of the adelic diagonal torus in their number field cover of
`GL_r(𝔸_K)`. Two realizations of the representation of `H̃_𝔸` with central character `ω` are
compared: induction from the quasicharacter `ω₀` of `H*_k H̃_{n,𝔸} Z̃_𝔸`, and induction from a
quasicharacter `ω_*` of the factorizable maximal abelian subgroup `H̃_{*,𝔸}`. The statements are
`Prop`-valued definitions in the namespace `Langlands.KazhdanPatterson`; this file proves none of
them. The objects are defined in `Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction`.

## The properties

`KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε` is stated for a restricted-product cocycle
`D` over the tame linear level with commutative coefficient group `A`, topologies on the local
covers making them topological groups with the lifted levels open at almost all places (`hOpen`),
the adelic topology `D.adelicTopology` on the cover (a topological group by
`D.adelic_isTopologicalGroup hOpen`), a lift `σ` of the rational embedding (`hσ`) and a character
`ε : A →* ℂˣ`. Write `T = kpAdelicTorusPreimage D` (`H̃_𝔸`),
`S = kpRationalPowerCenterSubgroup D c σ` (`H*_k H̃_{n,𝔸} Z̃_𝔸`) and `p` for
`kpNumberFieldAdelicProjection D`. For every character `ω` of `kpPowerCenterPreimage D c`
(`H̃_{n,𝔸} Z̃_𝔸`) with `IsKPEisensteinCharacter D c σ ε ω` (continuous, equal to `ε` on the
coefficients, trivial on the lifts of rational diagonal matrices):

1. there is `ω₀ : S →* ℂˣ` with `IsKPRationalExtension D c σ ω ω₀`;
2. for every such `ω₀`, every family `H` of local subgroups with
   `IsKPLocalMaximalAbelianFamily D H`, with `H̃_{*,𝔸} = kpAdelicLocalProduct D H` containing
   `H̃_{n,𝔸} Z̃_𝔸` (`hc`) and contained in `T` (`hT`), and every `ω' : H̃_{*,𝔸} →* ℂˣ` with
   `IsKPStarCharacter D c σ H̃_{*,𝔸} hc ω ω'` (continuous, equal to `ω` on `H̃_{n,𝔸} Z̃_𝔸`, trivial on
   the elements of `H̃_{*,𝔸}` that are lifts of rational diagonal matrices), with
   `Q = kpStarQuotient D c σ H = H̃_{*,𝔸} / (S ∩ H̃_{*,𝔸})` carrying the quotient topology and the
   Borel σ-algebra:
   - `Q` is compact;
   - there is a probability measure on `Q` invariant under the action of `H̃_{*,𝔸}` by left
     multiplication (`SMulInvariantMeasure`);
   - for every such measure `μ`:
     - for every `f ∈ kpTorusInducedFunctions p T S _ ω₀` and every `x ∈ T`, the integrand
       `kpTorusAverageIntegrand T H̃_{*,𝔸} S hT ω' f x`, `q ↦ ω'(h)⁻¹ f(h x)`, is integrable for
       `μ`;
     - there is a linear isomorphism
       `e : kpTorusInducedFunctions p T S _ ω₀ ≃ₗ[ℂ] kpTorusInducedFunctions p T H̃_{*,𝔸} hT ω'`
       with `e f = kpTorusAverage T H̃_{*,𝔸} S hT ω' μ f`, that is
       `(e f)(x) = ∫_Q ω'(h)⁻¹ f(h x) dμ`, which commutes with the representations
       `kpTorusInducedRepresentation` of `T` by right translation;
     - both representations `kpTorusInducedRepresentation p T S _ ω₀` and
       `kpTorusInducedRepresentation p T H̃_{*,𝔸} hT ω'` are irreducible
       (`Representation.IsIrreducible`: nonzero, with no invariant subspaces other than `0` and
       the whole space).

The inclusion `S ≤ T` used for the first space is
`kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ`. The induced functions are
continuous functions of finite level satisfying the left transformation law (see
`kpTorusInducedFunctions`).

**The measure.** The group `S ∩ H̃_{*,𝔸}` is normal in the commutative group `H̃_{*,𝔸}`, so `Q` is a
compact commutative group, and the invariant probability measures on it are its Haar measure of
total mass one. The statement asserts that one exists and that the conclusions hold for every one.
The integrand is a continuous function of `q` for `f` induced from `ω₀`, so its integral does not
depend on which invariant probability measure is used.

**The inclusions `hc` and `hT`.** They are premises, as in `KPThetaWhittakerProperties`. The
inclusion `hT` follows from the first clause of `IsKPLocalMaximalAbelianFamily` (every `H v` lies
in `kpLocalTorusPreimage D v`), since the image of `D.coverMap x` in `GL_r(𝔸_K)` has the images of
the `x v` as components (`projection_comp_coverMap` of
`Langlands.Covering.KazhdanPatterson.AdelicCocycle`). The inclusion `hc` holds for the covers of Kazhdan
and Patterson: the local components of an element of `H̃_{n,𝔸} Z̃_𝔸` are central in the local torus
covers, and a maximal abelian subgroup contains the center.

## The statement

`KPAdelicStoneVonNeumannStatement` asserts the properties for the cover of Kazhdan and Patterson:
for every number field `K` containing the `n`-th roots of unity (`hζ`), the data
`r, c, hc, ρ, J, hJ, s, hs, hcoeff, hTor` of
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` (as in
`KPEisensteinContinuationStatement`), all topologies on the local covers making them topological
groups with the lifted levels open at almost all places (`hOpen`) and the projections to
`GL_r(K_v)` local homeomorphisms, and every injective character `ε : μ_n(K) →* ℂˣ`,
`KPAdelicStoneVonNeumannProperties` holds. The local homeomorphism premise restricts the
topologies to those of Kazhdan and Patterson; it is not an argument of the properties, which are
well formed without it.

## The expected proof

1. **`ω₀`.** `H̃_{n,𝔸} Z̃_𝔸` is central in `H̃_𝔸` (the condition on the scalar ideles `δ` with
   `δ^(r-1+2rc)` an `n`-th power is the centrality condition), so `S` is the set of products
   `σ(t) m` with `t` rational diagonal and `m ∈ H̃_{n,𝔸} Z̃_𝔸`, and `ω₀(σ(t) m) = ω(m)` is well
   defined because `ω` is trivial on `H*_k ∩ H̃_{n,𝔸} Z̃_𝔸`.
2. **Compactness.** `H̃_{*,𝔸} / H̃_{n,𝔸} Z̃_𝔸` is compact: at every place the local quotient is
   finite, at almost all places it is the image of the compact lift of the integral torus, and
   `Q` is a quotient of it.
3. **Stone–von Neumann.** `H̃_𝔸` is a central extension of a commutative group whose commutator
   pairing is nondegenerate modulo `H̃_{n,𝔸} Z̃_𝔸`, and `S` (Lemma II.1.1,
   `KPAdelicTorusMaximalAbelianStatement`) and `H̃_{*,𝔸}` (Kazhdan and Patterson, p. 107) are
   maximal abelian subgroups. By §0.3 of Kazhdan and Patterson, the representation induced
   from a character of a maximal abelian subgroup extending `ω` is irreducible, and for two
   maximal abelian subgroups `A₁`, `A₂` with characters `χ₁`, `χ₂` agreeing on `A₁ ∩ A₂`, the map
   `f ↦ (x ↦ ∫_{A₂ / A₁ ∩ A₂} χ₂(a)⁻¹ f(a x) da)` (the operator `F₁₂` of p. 55) is an isomorphism
   between the two induced representations. With `A₁ = S`, `χ₁ = ω₀`, `A₂ = H̃_{*,𝔸}`, `χ₂ = ω'`,
   the characters agree on `S ∩ H̃_{*,𝔸}` by `IsKPRationalExtension` and `IsKPStarCharacter`.
4. **Smoothness.** Continuity and finite level are preserved by the average because `Q` is
   compact and the functions induced from `ω'` are supported on finitely many cosets of
   `H̃_{*,𝔸}` (a function of finite level vanishes outside the cosets whose commutator character
   is trivial on its level).

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.3,
  pp. 53–56 (PDF pp. 20–23), the Stone–von Neumann theorem and the operator `F₁₂` (p. 55);
  §II.1, pp. 107–109 (PDF pp. 74–76), Lemma II.1.1, the characters `ω₀` and `ω_*` and the
  averaging integral. Registered source `kazhdan-patterson-1984-metaplectic-forms`.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

## Provenance

The comparison is the one used by Kazhdan and Patterson on pp. 107–109. Their averaging integral
runs over `H̃_{n,𝔸} Z̃_𝔸 \ H̃_{*,𝔸}`; the statement uses `H̃_{*,𝔸} / (S ∩ H̃_{*,𝔸})`, a quotient of it by
a finite group, with an invariant probability measure, which gives the same integral. The
formulation of the induced spaces as continuous functions of finite level, the existence clause
for `ω₀`, and the quantification over all invariant probability measures are choices of this
formalization.
