# The principle of the constant term for the Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleStatement` states
the principle of the constant term for the meromorphically continued Eisenstein series of Kazhdan
and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1), in the form used in their
proof of the holomorphy assertion of Theorem II.1.3 and of the residue assertion of Theorem II.1.4.
The statement is the `Prop`-valued definition
`Langlands.KazhdanPatterson.KPEisensteinConstantTermPrincipleStatement`. This file does not
prove it.

## Setting

The data are those of `KPEisensteinConstantTermStatement`:
- a number field `K`, where `AdeleQuotient K` is assumed compact;
- `n`, `r`;
- a finite coefficient group `A` killed by `n`;
- restricted-product cocycle data `D` for `GL_r(𝔸_K)`, trivial on the tame integral levels, with
  the topological hypotheses `hOpen`, `hπ`;
- a lift `σ` of `GL_r(K)` over `AdelicGL.rational`;
- a character `ε` of `A`;
- a quasicharacter `ω` of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`, and
  real exponent `l` (`IsKPEisensteinExponent D c ω l`).

The continued Eisenstein series enters as in `KPEisensteinHolomorphyProperties`. It is a function
`Eis ν f g` together with an open set `U ⊆ ℂ^r`, with two properties:
- where `l + Re ν` is dominant (`IsKPEisensteinDominant`), `Eis ν f` is the Eisenstein series
  `kpEisensteinSeries D σ (F ν)` of every flat family `F` through `f ∈ 𝓕₀(ω)`
  (`IsFlatBorelFamily`);
- for every `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Eis ν f g` is meromorphic with domain of holomorphy
  `U` (`IsMeromorphicOn` of `Langlands.Analysis.Meromorphic.AnalyticSystems`).

These properties determine `Eis ν f g` for `ν ∈ U`. `U` is dense, and locally the function is a
quotient of holomorphic functions, so it is the restriction of a meromorphic function on `ℂ^r`.
That function is determined by its values on the open dominant region.

## Statement

Let `ν₀ ∈ ℂ^r` be any point, `a` and `q` scalar functions analytic at `ν₀`, with `q` not
identically zero near `ν₀` (`∃ᶠ ν in 𝓝 ν₀, q ν ≠ 0`), and `f ∈ 𝓕₀(ω)`. Write
`CT_B φ = borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) φ` for the
constant term along the Borel subgroup, as in `KPEisensteinConstantTermStatement`.

*Hypothesis.* There is a neighbourhood `W` of `ν₀` such that, for every `g`, the function
`ν ↦ a ν / q ν · CT_B(Eis ν f)(g)` agrees, at the points of `W ∩ U` where `q` does not vanish, with
a function holomorphic on `W`.

*Conclusion.* There are a neighbourhood `W` of `ν₀` and a function `H(ν)(g)` such that:
- `ν ↦ H ν g` is holomorphic on `W` for every `g`;
- `a ν / q ν · Eis ν f g = H ν g` for every `g` and every `ν ∈ W ∩ U` with `q ν ≠ 0`;
- every `H ν` with `ν ∈ W`, at `ν₀` included, is a smooth metaplectic form
  (`IsKPSmoothMetaplecticForm D σ ε`).

The point `ν₀` is arbitrary. In particular it may lie on the singular hyperplanes of the series,
which is the case in the residue computation at an exceptional `ω`. With `q = 1` the scalar is the
holomorphic function `a`. A nonconstant `q` allows normalizing factors with poles at `ν₀`, such as
products of completed Hecke L-functions at points where one of them has a pole. In words: the
singularities of the continued Eisenstein series near `ν₀` are no worse than those of its constant
term along the Borel subgroup.

## Mathematical background

This is the principle of the constant term in the theory of Eisenstein series of Langlands,
for the covers of Kazhdan and Patterson. They use it on p. 112 of *Metaplectic forms* in the proof
of Theorem II.1.3. On pp. 113–114 they use it with another scalar for the exceptional limit of
Theorem II.1.4. For linear groups the ingredients are in Mœglin–Waldspurger, *Spectral
decomposition and Eisenstein series* (1995):
- Proposition II.1.7 (pp. 92–93): constant terms of Eisenstein series along standard parabolic
  subgroups;
- Proposition I.3.4 (pp. 45–46): an automorphic form whose cuspidal components along all standard
  parabolic subgroups vanish is zero;
- Proposition IV.1.9 (p. 140): properties of the continued series;
- Proposition IV.1.11 (a) (p. 141): the singularities of the continued series lie on a locally
  finite set of root hyperplanes.

The argument below has two layers, because of the scope of these results. Chapter IV of
Mœglin–Waldspurger works with sections of a fixed finite set of types under the archimedean
maximal compact subgroup `K_∞` (IV.1.1–IV.1.3, pp. 135–137). The sections `f ∈ 𝓕₀(ω)` of the
statement are smooth and of finite level, and need not be `K_∞`-finite.

### Sections of finitely many `K_∞`-types

Let `f` be `K_∞`-finite, and write `Φ(ν) = a(ν)/q(ν) · E(ν, f)`.

*Polar divisor.* Near `ν₀` the singularities of `Φ` lie on the zero set of `q` and on finitely many
root hyperplanes (IV.1.11 (a)), which is an analytic hypersurface. Suppose that `Φ` is not
holomorphic near `ν₀`. Then some irreducible component `Z` of this hypersurface, passing through
points arbitrarily close to `ν₀`, carries a genuine pole. Take a generic smooth point `ν₁` of `Z`
that lies on no other component, and a local coordinate `t` near `ν₁` with `Z = {t = 0}`. There is a
least `m ≥ 1` such that `Ψ = t^m Φ` is holomorphic near `ν₁`, and then `Ψ` does not vanish
identically on `Z`. (A Laurent argument along arbitrary lines through `ν₀` would not do: the germ
`z₁/z₂` has a pole along `z₂ = 0` but is constant on every line through the origin not contained in
`{z₂ = 0}`.)

*The values on `Z`.* Near `ν₁` write `a/q = t^{-k} h` with `h` holomorphic, and let `e` be the order
of the pole of `E` along `Z` (`e = 0` if `Z` is not a singular hyperplane of `E`). Then
`d = t^{k+e} a/q` is a holomorphic scalar with `d · E = t^j Ψ` holomorphic, where `j = k + e − m ≥ 0`.
Proposition IV.1.9 (d) applies to `d · E` and to the holomorphic differential operator `∂_t^j`.
The values of `∂_t^j (d · E)` are automorphic forms, and their constant terms along standard
parabolic subgroups `P'` are given by the formula of Proposition II.1.7. On `Z` these values are
`j! Ψ`. So the values `Ψ(ν)`, `ν ∈ Z` near `ν₁`, are automorphic forms. Their constant term along
`B` is the restriction to `Z` of `t^m · (a/q · CT_B E)`, which vanishes because the hypothesis
makes `a/q · CT_B E` holomorphic.

*Larger parabolic subgroups.* On the covers, the inducing data are representations of the preimage
`T̃` of the torus. This group may be nonabelian. Kazhdan and Patterson realize these
representations as induced from the quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸`, and every such
representation is cuspidal for `T̃`. For `P'` with Levi `M'` larger than the torus, the analogue of
Proposition II.1.7 (ii) writes the constant term along `P'` as a sum of Eisenstein series on the
preimage of `M'`, induced from such representations of `T̃`. Their cuspidal components along `M'`
vanish, as in Proposition IV.1.9 (b)(ii) for `M'`. These components are given by integrals against
cusp forms on `M'`, which commute with `∂_t^j`, multiplication by holomorphic scalars and
restriction to `Z`. So the cuspidal components of `Ψ(ν)` along `M'` vanish too. Proposition I.3.4
then gives `Ψ(ν) = 0` for `ν ∈ Z` near `ν₁`, which contradicts the choice of `m`.

*Removability.* Hence `Φ` has no polar hypersurface near `ν₀`. It is holomorphic off an analytic
subset of codimension at least two, and it extends holomorphically across that subset by the
Riemann extension theorem. This gives the family `H`. Its values are automorphic forms. Near a
point `ν₂`, take a holomorphic `s`, a power of `q` times equations of root hyperplanes, such that
`d = s · a/q` is holomorphic and `d · E = s · H`. Along a generic line through `ν₂`, `s` vanishes at
`ν₂` to some finite order `j`. The `j`-th derivative of `s · H` in that direction is, at `ν₂`, a
nonzero multiple of `H(ν₂)`. Proposition IV.1.9 (d) applies to it.

### General smooth sections

For a smooth section `f` of finite level the argument needs a continuation estimate that the
pointwise meromorphy in the statement does not supply. Near every point there should be a
holomorphic scalar `d` clearing the poles, such that the family `ν ↦ d(ν) E(ν, f)` is holomorphic
with values of a common finite level. On compact parameter sets, all its derivatives under the
universal enveloping algebra should be bounded by constants times one common power of the adelic
height. For linear adelic groups an estimate of this form is Theorem 1 of Lapid, *A remark on
Eisenstein series*. The argument uses the analogue for the finite central covers here. Kazhdan and
Patterson (p. 109) continue the series as a meromorphic function with values in a space of slowly
increasing functions, but they do not state such a uniform derivative estimate.

Given the estimate, project `f` to its `K_∞`-isotypic components, `f = Σ_τ f_τ`. The projection
commutes with the continued series and with `CT_B`, so the hypothesis holds for every `f_τ` on the
same neighbourhood. The first layer then makes every `a/q · E(ν, f_τ)` holomorphic there. Cauchy
integrals over small circles in complex lines that avoid the polar set transfer the bounds from
the regular points to every point. They give the locally uniform convergence of the sum over `τ`,
hence the holomorphic family `H`. They also give the continuity, smoothness, common finite level
and uniform moderate growth of every `H(ν)`. The centre of the universal enveloping algebra acts on
`E(ν, f)` through the infinitesimal character of the induced representation, which depends
polynomially on `ν`. Passing to the limit shows that every `H(ν)` is an eigenfunction of the
centre, hence finite under it. Genuineness and invariance under `σ(GL_r(K))` pass to limits as
well, so every `H(ν)` satisfies `IsKPSmoothMetaplecticForm`.
