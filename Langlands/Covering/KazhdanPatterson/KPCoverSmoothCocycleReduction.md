# The intertwining cocycle for smooth Kazhdan–Patterson sections, from the continuity of composites

Module `Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleReduction`, namespace
`Langlands.KazhdanPatterson`.

## What the module contains

The theorem `kpCoverSmoothIntertwiningCocycleStatement_of_inputs` proves

`KPCoverSmoothSectionsStatement.{u} → KPCoverSmoothConstantTermStatement.{u} →
KPCoverSmoothCompositionContinuityStatement.{u} → KPCoverSmoothIntertwiningCocycleStatement.{u}`.

The target `KPCoverSmoothIntertwiningCocycleStatement` (module
`Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleStatement`) is the cocycle relation
`M(w'w, ν) = M(w', wν) M(w, ν)` of Bernstein and Lapid, *On the meromorphic continuation of
Eisenstein series*, Theorem 2.3 (5), for all the sections `𝓕₀(ω)` of the adelic
Kazhdan–Patterson cover of `GL_r` over a number field. The inputs are:

- `KPCoverSmoothSectionsStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`): Theorem 2.3 (1), (3), (4),
  (6) for these sections. The proof uses its first three parts: the Eisenstein families with one
  domain for each character, the intertwining families with values in the section spaces, and
  the functional equation.
- `KPCoverSmoothConstantTermStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleStatement`): the continued Borel
  constant term `Σ_w [M(w, ν) f]_{wν}` (Bernstein–Lapid (6.17) and §8.5; Kazhdan–Patterson,
  *Metaplectic forms*, Proposition II.1.2).
- `KPCoverSmoothCompositionContinuityStatement`, stated in this module and described below.

This module proves none of the three inputs.

## The input statement

`WeilHilbertSymbol.KPCoverSmoothCompositionContinuity` has the data and binders of
`WeilHilbertSymbol.KPCoverSmoothIntertwiningCocycle` without the continuation `M₂` for
`w' * w`. For `ω` with real exponent `l`, a permutation `w`, the conjugate character `ω₁`, a
permutation `w'` and a section `f ∈ 𝓕₀(ω)`, take

- a continuation `M₁` of the intertwining integral for `w` on `f`, meromorphic in `ν` with
  domain `D₁` for every `g`, with `M₁ ν ∈ 𝓕₀(ω₁)` for `ν ∈ D₁`;
- a family `MQ h` of continuations of the intertwining integral for `w'` on every
  `h ∈ 𝓕₀(ω₁)`, meromorphic with one domain `DQ` for all `h`.

The statement asserts that for every `ν₀ ∈ D₁` with `kpWeylParameter w ν₀ ∈ DQ` and every `g`,
the function `ν ↦ MQ (M₁ ν) (kpWeylParameter w ν) g` is continuous at `ν₀`.
`KPCoverSmoothCompositionContinuityStatement` quantifies it over the data of
`KPCoverSmoothSectionsStatement`, an injective `ε` and a covolume-one Haar measure on `𝔸_K`.

### Origin

The statement is derived; no cited source states it. In Bernstein–Lapid the sections are
finite under the archimedean maximal compact subgroup. Then `M(w, ν) f` takes values in a
finite-dimensional space (Theorem 2.3 (3)), so the composite `M(w', wν) M(w, ν) f` is
meromorphic, and the cocycle relation follows from its value at generic `ν` (§8.6, p. 225).
The sections `𝓕₀(ω)` of Kazhdan–Patterson, §II.1 (p. 108), are smooth under the archimedean
maximal compact subgroup and invariant under some open subgroup of the finite-adelic one: they
are smooth of finite level, not compact-finite. For them the value `M₁ ν` moves in an
infinite-dimensional space. The functions `ν ↦ MQ h ν g`, holomorphic for each fixed `h` and
`g`, then say nothing about the composite. The continuity statement is the extra analytic input
needed to pass from generic points to all points of the domain.

What Kazhdan and Patterson state about the intertwiners is the following. Proposition II.1.2
(p. 110) introduces the intertwiner `I_w` on `𝓕₀` and the corresponding operator `I*_w` on the
second realization `𝓕_*` of the sections. The last display on p. 110 writes `I*_w`, on
factorizable sections, as a global quotient of Hecke L-functions times the tensor product of
the local intertwiners multiplied by their local normalizing factors; the global quotient
restores those factors. On p. 111 they conclude that `I*_w` continues as a meromorphic operator,
because the L-functions continue meromorphically. They also locate its singularities in the
open dominant chamber on the hyperplanes `T_α`. Bernstein–Lapid, Theorem 2.3 (6), locates the
singularities of `M(w, λ) φ` for each fixed compact-finite `φ`. Neither source states estimates
uniform over a fixed-level space of smooth sections. The route below derives the continuity
statement from such estimates. It is conditional on them.

*Assumption (fixed-level operator form).* Fix an open compact subgroup `K'` of the finite-adelic
maximal compact subgroup with `f` invariant under `K'`. Let `𝓕₀(ω)^{K'}` and `𝓕₀(ω₁)^{K'}` be the
`K'`-invariant sections, with Fréchet topologies of smooth vectors. Assume that near `ν₀`
there are a polynomial `d₁` and near `wν₀` a polynomial `d`, products of root-hyperplane
equations, with two properties. First, `ν ↦ d₁(ν) M(w, ν)` and `μ ↦ d(μ) M(w', μ)` are holomorphic
families of continuous operators `𝓕₀(ω)^{K'} → 𝓕₀(ω₁)^{K'}` and
`𝓕₀(ω₁)^{K'} → 𝓕₀(ω₂)^{K'}`, holomorphic in the Fréchet topology. Second, off the zero sets of
`d₁` and `d`, these operators continue the intertwining integrals.

*Derivation under the assumption.*

1. *Level.* The intertwining integral commutes with right translation, and the flat family
   through a `K'`-invariant section is `K'`-invariant. So `M₁ ν` is `K'`-invariant on the regular
   parameters. For each `k ∈ K'` and `g`, `ν ↦ M₁ ν (g k) - M₁ ν g` is meromorphic on `D₁` and
   vanishes on an open nonempty set, so it vanishes on `D₁` by the identity theorem. Hence
   `M₁ ν ∈ 𝓕₀(ω₁)^{K'}` for `ν ∈ D₁`. The same holds for `MQ h` with `h ∈ 𝓕₀(ω₁)^{K'}` on `DQ`.
2. *Identification.* Off the zero sets of `d₁` and `d`, the operator values and the given
   functions continue the same intertwining integrals. By the uniqueness of continuations
   (`IsKPIntertwiningContinuation.eq`, below), `M₁ ν = d₁(ν)⁻¹ (d₁ M)(w, ν) f` for `ν ∈ D₁` near
   `ν₀` off `d₁ = 0`. Likewise `MQ h μ = d(μ)⁻¹ (d M)(w', μ) h` for `μ ∈ DQ` near `wν₀` off
   `d = 0`, for every `h ∈ 𝓕₀(ω₁)^{K'}`.
3. *Equicontinuity.* `DQ` is open, so it contains a closed polydisc `P` around `wν₀`, and every
   `MQ h` with `h ∈ 𝓕₀(ω₁)^{K'}` is holomorphic on `P`. For a direction `v` transverse to the
   root hyperplanes and a small radius, the circles `μ + ζ v` with `|ζ| = ρ` avoid `d = 0` for
   all `μ` near `wν₀`. On this compact set of circle points the operators `d⁻¹ (d M)(w', ·)` are
   equicontinuous (Banach–Steinhaus). The Cauchy formula
   `MQ h μ g = (2πi)⁻¹ ∮ MQ h (μ + ζ v) g ζ⁻¹ dζ` then shows that the functionals
   `h ↦ MQ h μ g` are equicontinuous for `μ` near `wν₀`.
4. *Continuity of `M₁`.* The same argument on a polydisc around `ν₀` in `D₁` shows that
   `ν ↦ M₁ ν` is continuous into `𝓕₀(ω₁)^{K'}` near `ν₀`. Point evaluations are continuous on that
   Fréchet space, and the Cauchy formula holds pointwise.
5. *Conclusion.* Split `MQ (M₁ ν) (wν) g - MQ (M₁ ν₀) (wν₀) g` as
   `[MQ (M₁ ν) (wν) g - MQ (M₁ ν₀) (wν) g] + [MQ (M₁ ν₀) (wν) g - MQ (M₁ ν₀) (wν₀) g]`. The first
   bracket tends to `0` by steps 3 and 4. The second tends to `0` because `MQ (M₁ ν₀)` is
   holomorphic at `wν₀ ∈ DQ`.

## Proof of the reduction

`WeilHilbertSymbol.kpCoverSmoothIntertwiningCocycle_of_inputs` proves the cocycle relation for
fixed data from the parts of `KPCoverSmoothSectionsStatement`, the constant term and the
continuity statement. The universally quantified theorem applies it to the given data. The
proof follows Bernstein–Lapid, §8.6 (p. 225). Write `ω₁ = ʷω` and `ω₂ = ʷ'ω₁` for the Weyl conjugates
(`isConjugateCharacter_iff_kpEisensteinWeylCharacter`). The conjugate of `ω` by `w' * w` is
`ω₂` (`kpEisensteinWeylCharacter_mul`), and `IsKPEisensteinExponent.weyl` and
`IsKPEisensteinCharacter.weyl` give the exponents and the character properties of `ω₁` and `ω₂`.

1. **Chosen families.** `KPCoverSmoothSectionsStatement` gives Eisenstein families `E₀`, `E₁`,
   `E₂` for `ω`, `ω₁`, `ω₂` with domains `U₀`, `U₁`, `U₂`. It also gives intertwining families
   with values in the section spaces: `N₀` for `(ω, w' * w)`, `N₁` for `(ω₁, w')`, and `N₂ u`
   for `(ω₂, u)` and every permutation `u`. Their domains `V₀`, `V₁`, `V₂ u` are open and
   dense, being domains of meromorphy (`isOpen_dense_of_isMeromorphicOn`, applied at the zero
   section).
2. **The generic set.** Let `R₂` be the set of `μ` for which the real parts of `l₂ + μ` are
   pairwise distinct, with `l₂ i = l (w⁻¹ (w'⁻¹ i))` the exponent of `ω₂`. Let `G` be the set
   of `ν` with `ν ∈ D₁ ∩ D₂ ∩ U₀ ∩ V₀`, `wν ∈ DQ ∩ U₁ ∩ V₁` and
   `w'wν ∈ U₂ ∩ ⋂_u V₂ u ∩ R₂`. It is dense. `R₂` is open and dense
   (`kpExponentRegular_isOpen_dense`), and the Weyl action is a homeomorphism of `ℂʳ`
   (`kpWeylParameterHomeomorph`), so the preimages are open and dense
   (`kpWeylParameter_preimage_isOpen_dense`).
3. **Functional equations at `ν ∈ G`.** Put `μ = wν` and `μ₂ = w'wν = w'μ`
   (`kpWeylParameter_mul`). The functional equation applies to `(f, w)` with the given `M₁`,
   to `(f, w' * w)` with `N₀ f`, and to `(M₁ ν, w')` at `μ` with `N₁ (M₁ ν)`. It gives
   `E₂ (N₀ f ν) μ₂ = E₀ f ν = E₁ (M₁ ν) μ = E₂ (N₁ (M₁ ν) μ) μ₂`. Both sections
   `N₀ f ν` and `N₁ (M₁ ν) μ` lie in `𝓕₀(ω₂)`.
4. **Detection by the constant term.** For both sections, `KPCoverSmoothConstantTermStatement`
   at `μ₂`, with the families `N₂ u`, expands the Borel constant term of their equal Eisenstein
   values as `Σ_u [N₂ u h μ₂]_{uμ₂}`. `kpWeylExpansion_one_eq_of_constantTerm` makes the
   identity terms equal. On the identity term, `N₂ 1 h μ₂ = h`: the constant family `h`
   continues the intertwining integral for the identity (`borelIntertwiningIntegral_one`), and
   continuations are unique. Hence `N₀ f ν = N₁ (M₁ ν) μ`.
5. **Comparison with the given continuations.** Continuations of the same intertwining
   integral agree on the intersection of their domains (`IsKPIntertwiningContinuation.eq`).
   This gives `M₂ ν = N₀ f ν` and `MQ (M₁ ν) μ = N₁ (M₁ ν) μ`. So
   `M₂ ν = MQ (M₁ ν) (wν)` for every `ν ∈ G`.
6. **All points.** Let `ν₀ ∈ D₁ ∩ D₂` with `wν₀ ∈ DQ`, and fix `g`. The function
   `ν ↦ M₂ ν g` is holomorphic on the open set `D₂`, hence continuous at `ν₀`. The continuity
   statement makes `ν ↦ MQ (M₁ ν) (wν) g` continuous at `ν₀`. The two functions agree on the
   dense set `G`, so they agree at `ν₀` (`eq_of_continuousAt_of_eqOn_dense`).

## Auxiliary results

- `eq_of_continuousAt_of_eqOn_dense`: two functions into a Hausdorff space that are continuous
  at a point and agree on a dense set agree at the point. The point lies in the closure of the
  set, and limits along the set are unique.
- `kpWeylParameter_mul`: `kpWeylParameter (u * w) = kpWeylParameter u ∘ kpWeylParameter w`.
- `kpWeylParameterHomeomorph` and `kpWeylParameter_preimage_isOpen_dense`: the Weyl action on
  `ℂʳ` is a homeomorphism with inverse the action of `w⁻¹`. Preimages of open dense sets are
  therefore open and dense.
- `kpExponentRegular_isOpen_dense`: for `a : Fin r → ℝ`, the set of `μ ∈ ℂʳ` with
  `i ↦ a i + Re μᵢ` injective is open and dense. It is the intersection, over `i ≠ j`, of the
  complements of the real affine hyperplanes `Re μᵢ - Re μⱼ = a j - a i`. Each is the preimage
  of the complement of a point under a surjective real linear functional, and the open mapping
  theorem for finite-dimensional spaces makes it dense.
- `exists_isKPRegularParameter` and `IsKPRegularParameter.mono`: `R₀`-regular parameters exist
  for every `R₀`. Regularity for `R₁` implies regularity for every `R₀ ≤ R₁`.
- `IsKPIntertwiningContinuation.eq`: two continuations of the same intertwining integral, each
  meromorphic in `ν` for every `g`, agree on the intersection of their domains. On the open,
  nonempty set of sufficiently regular parameters both equal the integral of the flat family
  divided by the nonvanishing height character (`borelHeightCharacter_ne_zero`). Then
  `IsMeromorphicOn.eq_of_eqOn_isOpen` applies.
- `kpWeylExpansion_one_eq_of_constantTerm`: let `e = e'` have Borel constant terms
  `Σ_w F(N w)(wν)` and `Σ_w F(N' w)(wν)`, with `N w` and `N' w` in `kpEisensteinSections` of
  `ʷω`, at a parameter
  `ν : Fin r → ℂ` for which the real parts of `l + ν` are pairwise distinct. Then
  `N 1 = N' 1`. The argument of `kpEisenstein_injOn_of_continuedConstantTerm` (module
  `Langlands.Covering.KazhdanPatterson.KPEisensteinGenericInjectivity`) is repeated for a
  parameter in all of `ℂʳ` and for two separate expansions. By `kpFlatBorelFamily_covariance`,
  the `w`-terms transform under the lifted power-center torus by the character
  `kpEisensteinTwist (wν) (ʷω)` times the half modulus. These characters are pairwise distinct
  (`kpEisensteinWeylTwists_injective`) and hence linearly independent, so the difference of the
  identity terms vanishes. The flat height multiplier never vanishes, which gives `N 1 = N' 1`.
  This is the analogue, for the Kazhdan–Patterson cover and smooth sections, of the injectivity
  of `φ ↦ E(φ, λ)` for generic `λ` on a fixed finite-dimensional space of sections in the Remark
  at the end of Bernstein–Lapid, §8.5 (p. 225).
