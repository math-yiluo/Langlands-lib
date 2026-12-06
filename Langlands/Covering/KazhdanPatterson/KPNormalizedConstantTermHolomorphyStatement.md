# Holomorphy of the normalized constant term of the Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermHolomorphyStatement` states
the analytic core of the last assertion of Theorem II.1.3 of Kazhdan and Patterson (*Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), §II.1, pp. 112–113). The assertion is about the constant term
along the Borel subgroup of the continued Eisenstein series, normalized by the completed
L-functions of the root characters. That normalized constant term is holomorphic near every point
of the closed positive chamber `Ω₊` off the hyperplanes `T_α`. The module has two `Prop`-valued
definitions:
- `Langlands.KazhdanPatterson.KPNormalizedConstantTermHolomorphyProperties`, for a cover given by
  restricted-product cocycle data;
- `Langlands.KazhdanPatterson.KPNormalizedConstantTermHolomorphyStatement`, for the cover of
  Kazhdan and Patterson.

This file does not prove them.

## Setting

`KPNormalizedConstantTermHolomorphyProperties` has the same data as `KPEisensteinHolomorphyProperties`
(module `Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement`):
- a number field `K`, where `AdeleQuotient K` is assumed compact (an instance argument, needed by
  `borelConstantTerm`);
- `n`, `r`;
- a coefficient group `A` killed by `n`;
- restricted-product cocycle data `D` for `GL_r(𝔸_K)`, trivial on the tame integral levels, with
  the topological hypotheses `hOpen`, `hπ`;
- a lift `σ` of `GL_r(K)` over `AdelicGL.rational`;
- a character `ε` of `A`.

The definition quantifies over:
- quasicharacters `ω` of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω` and
  real exponent `l` (`IsKPEisensteinExponent D c ω l`);
- Hecke characters `χ i j` that are the root characters `ω_α^n` of the positive roots `α = (i, j)`,
  `i < j` (`IsKPRootPowerHeckeCharacter D c ω i j (χ i j)`);
- functions `Λ i j : ℂ → ℂ` that are completed L-functions of `χ i j`
  (`HeckeCharacter.IsCompletedLFunction`);
- a function `Eis ν f g` and an open set `U ⊆ ℂ^r` with the two defining properties of the continued
  Eisenstein series, copied from `KPEisensteinHolomorphyProperties`:
  - where `l + Re ν` is dominant (`IsKPEisensteinDominant`), `Eis ν f` is the Eisenstein series
    `kpEisensteinSeries D σ (F ν)` of every flat family `F` through `f ∈ 𝓕₀(ω)`
    (`IsFlatBorelFamily`);
  - for every `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Eis ν f g` is meromorphic with domain of holomorphy
    `U` (`IsMeromorphicOn`).

`KPNormalizedConstantTermHolomorphyStatement` fixes the data as in `KPEisensteinHolomorphyStatement`.
The cover is `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, built from the Hilbert symbol of
Kazhdan and Patterson, with parameter `c`. The lift is the rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, `A = μ_n(K)`, and `ε` is any injective
character of `μ_n(K)`. The statement asserts `KPNormalizedConstantTermHolomorphyProperties` for these
data. It also takes `[CompactSpace (AdeleQuotient K)]` as an instance argument, as
`KPEisensteinConstantTermStatement` does. This is no restriction, because the Library proves the
compactness (`compactSpace_adeleQuotient`).

## Statement

Write `CT_B φ = borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) φ` for the
constant term along the Borel subgroup, as in `KPEisensteinConstantTermStatement`. Let `f ∈ 𝓕₀(ω)`
and `ν₀ ∈ ℂ^r` satisfy two conditions:
- `l + Re ν₀` lies in the closed dominant chamber: `l j + Re ν₀ j ≤ l i + Re ν₀ i` for `i < j`. This
  is the region `Ω₊` of Kazhdan and Patterson.
- `ν₀` lies off the hyperplanes `T_α`: for every `i < j` the idele class character
  `χ i j · ‖·‖^{n(ν₀ i − ν₀ j)}` is not `‖·‖`.

Then there is a neighbourhood `W` of `ν₀` such that, for every `g` in the cover, there is a function
`h` holomorphic on `W` with

`∏_{i<j} Λ i j (1 + n(ν i − ν j)) · CT_B(Eis ν f)(g) = h ν`

at every `ν ∈ W ∩ U` at which every `Λ i j` is analytic at `1 + n(ν i − ν j)`.

The normalizing product and the restriction to the points where every factor is analytic are those
of `KPEisensteinHolomorphyProperties`, whose conclusion has the same form for the series itself.
The neighbourhood `W` does not depend on `g`. Kazhdan and Patterson (p. 112) invoke the principle
of the constant term for the normalized series in this direction: the singularities of a
meromorphic scalar times the continued series are determined by those of the same scalar times its
Borel constant term. A general extension criterion of this kind is Proposition I.4.10 of
Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series*. It applies to families of
automorphic forms under its own hypotheses on the family, and it requires holomorphic continuations
of the cuspidal components of the constant terms along all standard parabolic subgroups, not only
along the Borel subgroup. Near `ν₀` the product of the `Λ i j` is a quotient of functions analytic
at `ν₀`, because each `Λ i j` is meromorphic. So suppose that the corresponding implication holds
for this Eisenstein family: holomorphy near `ν₀` of such a scalar times the Borel constant term,
uniformly in `g`, implies holomorphy of the same scalar times the series. Suppose also that the root
characters are Hecke characters. Then this statement gives the holomorphy assertion
`KPEisensteinHolomorphyStatement`.

## Mathematical background

Theorem II.1.3 of Kazhdan and Patterson is stated on p. 111. They prove its holomorphy assertion on
pp. 112–113 in two steps. First, by the principle of the constant term, the singularities of the
normalized series are determined by those of its constant term along the Borel subgroup. Second,
the normalized constant term is analytic on `Ω₊ − ⋃ T_α`. This module states the second step. The
page of `KPEisensteinHolomorphyStatement` describes their argument in more detail and corrects two
of its statements.

By Proposition II.1.2 (p. 110) the constant term of `E(g, ω, f₀)` is `Σ_w I_w f₀`. Here and below
`ω` stands for `ω|·|^ν`. Kazhdan and Patterson transfer the section to the model `𝓕_*(ω_*)`,
where by p. 109 it is a finite sum of pure tensors `⊗_v f_{*,v}`. On p. 112 they write the
normalized constant term for one pure tensor; the general case follows by linearity. For a pure
tensor it is

`Σ_{w ∈ W} ∏_{α>0, wα>0} L(‖·‖ ω_α^n) · ∏_{α>0, wα<0} L(‖·‖ (ω_α^n)^{-1}) · ⊗_v I''_{w,v}(f_{*,v})`.

The local operators `I''_{w,v}` are the local intertwining operators normalized by the local
`ε`-factors and local L-factors of the root characters. The functional equation
`L(ω_α^n) = ε(ω_α^n) L(‖·‖ (ω_α^n)^{-1})` relates this to the normalization of `I_w` by
`∏_{α>0, wα<0} L(ω_α^n) L(‖·‖ω_α^n)^{-1}`. A completed Hecke L-function `L(ψ)` is holomorphic
except where `ψ` is `1` or `‖·‖`. So in `Ω₊` the singularities lie on the sets
`T_α = {ω_α^n = ‖·‖}` and `{ω_α^n = 1}`, and the content of the statement is that there is no
singularity along `ω_α^n = 1`.

The polar divisor near a singular point of `Ω₊ − ⋃ T_α` is invariant under the stabilizer of the
point in the Weyl group (functional equations and Proposition I.2.3 b)). It is a union of
hyperplanes `{ω_α^n = 1}`. Kazhdan and Patterson conclude that it suffices to treat points where
exactly one positive root has trivial root character. They say that this root is necessarily
simple, which does not hold in the closed chamber. Take `n = 1`, `GL₃` over `ℚ`, trivial `ω` and
`ν₀ = (i, −2i, i)`. The root characters at `ν₀` for `(1,2)`, `(2,3)`, `(1,3)` are `‖·‖^{3i}`,
`‖·‖^{−3i}` and `1`, so the point lies in the closed chamber and off every `T_α`, and only the
nonsimple root `(1,3)` has trivial root character. A proof must therefore supply its own reduction
to the case of a simple root.

At a point where only the simple root `α₀`, with reflection `s`, has `ω_{α₀}^n = 1`, Kazhdan and
Patterson pair the terms for `w` and `w s`. The reflection `s` permutes the positive roots other
than `α₀`, and `α₀` is inverted by exactly one of `w`, `w s`. On the divisor `ω_{α₀}^n = 1` the
character is fixed by `s`. So the L-factors of the two terms for the roots other than `α₀` agree
after relabelling by `s`. The remaining factors are `L(‖·‖ ω_{α₀}^n)` and
`L(‖·‖ (ω_{α₀}^n)^{-1})`. In the parameter transverse to the divisor they have poles with opposite
residues. The residues cancel if `α_s(⊗_v I''_{s,v} f_{*,v}) = ⊗_v f_{*,v}` on the divisor, where
`α_s` identifies the spaces of the two extensions `^sω_*` and `ω_*` of the same character. By their
Lemmas I.2.5 and I.6.2 the left side is a positive multiple of the right side. Since `I''_{s,v}`
squares to the identity, the multiple is `1`.
