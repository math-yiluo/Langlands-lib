# The Borel constant term of the continued Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermStatement` states that the
constant term along the Borel subgroup of the meromorphically continued Eisenstein series of
Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1) is meromorphic, with
the domain of holomorphy of the series, and equals the sum over the Weyl group of the continued
intertwining integrals. The module has two `Prop`-valued definitions in the namespace
`Langlands.KazhdanPatterson`:

- `KPContinuedConstantTermProperties`, for a cover given by restricted-product cocycle data;
- `KPContinuedConstantTermStatement`, for the cover of Kazhdan and Patterson.

This file does not prove them.

## Setting

The data are those of `KPNormalizedConstantTermHolomorphyProperties` (module
`Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermHolomorphyStatement`): a number field
`K` with `AdeleQuotient K` compact (an instance argument, needed by `borelConstantTerm`; the
Library proves it as `compactSpace_adeleQuotient`), `n`, `r`, a coefficient group `A` killed by
`n`, restricted-product cocycle data `D` for `GL_r(𝔸_K)` trivial on the tame integral levels, with
the topological hypotheses `hOpen`, `hπ`, a lift `σ` of `GL_r(K)` over `AdelicGL.rational`, and a
character `ε` of `A`.

The definition quantifies over a quasicharacter `ω` of `kpPowerCenterPreimage D c` with
`IsKPEisensteinCharacter D c σ ε ω` and real exponent `λ` (written `l`), and over a function
`Eis ν f g` with an open set `U ⊆ ℂʳ` satisfying the two defining properties of the continued
Eisenstein series, copied from `KPEisensteinHolomorphyProperties`:

- where `λ + Re ν - ρ` lies in the open dominant chamber (`IsKPEisensteinDominant`), `Eis ν f` is
  the Eisenstein series `kpEisensteinSeries D σ (F ν)` of every flat family `F` through
  `f ∈ 𝓕₀(ω)`;
- for every `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Eis ν f g` is meromorphic with domain of holomorphy
  `U` (`IsMeromorphicOn`).

## Statement

For every `f ∈ 𝓕₀(ω)` there are an additive Haar measure `μ` on `𝔸_K` with
`IsCovolumeOneAdeleHaar μ` (`meas(𝔸_K / K) = 1`), functions `Mw w : ℂʳ → (cover → ℂ)` for the
permutations `w`, and a set `DM ⊆ ℂʳ` with:

1. for every `w` and every `g`, `ν ↦ Mw w ν g` is meromorphic with domain of holomorphy `DM`;
2. where `λ + Re ν - ρ` lies in the open dominant chamber,
   `I_w (F ν) g = ‖t‖^{wν} Mw w ν g` for the flat family `F` through `f`, the intertwining
   integral `I_w = borelIntertwiningIntegral … μ w` and the diagonal `t` of an Iwasawa
   factorization of the image of `g`; here `(wν)ᵢ = ν(w⁻¹ i)` and
   `‖t‖^ν = ∏ᵢ ‖tᵢ‖^{νᵢ}` (`borelHeightCharacter`);
3. for every `g`, `ν ↦ borelConstantTerm (Eis ν f) g` is meromorphic with domain of holomorphy
   `U`;
4. at every `ν ∈ U ∩ DM` and every `g`,

   `borelConstantTerm (Eis ν f) g = ∑_w flatBorelFamily (Mw w ν) (wν) g`,

   that is `∑_w ‖t‖^{wν} Mw w ν g`.

The constant term is `borelConstantTerm` with the unipotent lifts
`kpNumberFieldUnipotentLiftFamily`, as in `KPEisensteinConstantTermStatement` and
`KPNormalizedConstantTermHolomorphyStatement`. Clauses 1 and 2 say that `Mw w` is the
continuation of the intertwining integral `M(w, ν) f` in the sense of
`KPEisensteinContinuationProperties`, normalized by the height character so that its values are
sections at parameter `0`. Clause 4 has the form of the continued Borel expansion assumed as the
last hypothesis of `kpEisensteinContinuationProperties_of_continuedConstantTerm` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationFromConstantTerm`). There the
expansion is assumed on zero-sum parameters (`BorelZeroSumParameters r`), for all sections at
once, on one set `U ω` on which the series and every intertwining family are meromorphic. Here it
is stated for one section, for `ν ∈ ℂʳ`, on `U ∩ DM` with `DM` depending on the section.

The measure is asserted to exist rather than given: the intertwining integrals for any two
measures with `meas(𝔸_K / K) = 1` agree, since such measures are equal Haar measures.

## Mathematical background

In the range of absolute convergence, Proposition II.1.2 of Kazhdan and Patterson (p. 110) is the
identity of clause 4; the Library proves it as `kpEisensteinConstantTerm` (statement
`KPEisensteinConstantTermStatement`), with each intertwining integral absolutely convergent there.
The statement continues this identity to the whole parameter space, as Kazhdan and Patterson do
implicitly on pp. 111–112 when they read off the singularities of the continued series from the
continued intertwining operators. For linear groups, Mœglin and Waldspurger (*Spectral
decomposition and Eisenstein series*) prove the constant-term formula in the range of convergence
in II.1.7 and its continuation in IV.1.9 (c)(iii).

The content beyond the convergent range is twofold. First, the intertwining integrals continue
meromorphically in `ν` (Theorem II.1.3, first part; Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3 (3)). Second, the constant term of the continued
series is holomorphic on `U`. This does not follow from the pointwise meromorphy of
`ν ↦ Eis ν f g` alone: the constant term integrates over a compact quotient of the unipotent
radical, which needs a bound on `Eis ν f` uniform on compact sets of group elements, locally in
`ν`. It follows from the continuation of the series as a meromorphic function with values in a
Fréchet space of smooth functions of uniform moderate growth (the space `F^R_smth` of
Bernstein–Lapid, Corollary of §8.6; its values at regular points are automorphic forms only for
sections finite under the archimedean compact subgroup; for this cover
`KPCoverSmoothEisensteinMeromorphicContinuation`), whose singularities lie along root hyperplanes
(Bernstein–Lapid, Theorem 2.3 (6)): at a point of `U` every pointwise function is holomorphic, so the
Fréchet-valued continuation is holomorphic there, and the constant term at `g` is a continuous linear
functional of it. Then both sides of clause 4 are meromorphic in `ν` and agree on the open
convergent range, so they agree where both are holomorphic.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33): §II.1, p. 109,
  the meromorphic continuation on `U × 𝓕₀(U)`; p. 110, Proposition II.1.2; p. 111,
  Theorem II.1.3.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), source `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
  Theorem 2.3 (1), (3), (6) and the Corollary at the end of §8.6.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
  University Press, 1995, source `moeglin-waldspurger-1995-spectral-decomposition`: II.1.7,
  p. 92 (the constant-term formula in the range of convergence), and IV.1.9 (c)(iii), p. 140 (its
  continuation).
