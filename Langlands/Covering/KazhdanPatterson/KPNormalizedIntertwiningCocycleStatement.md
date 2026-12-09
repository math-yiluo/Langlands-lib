# Simple-root divisors and the cocycle relation of the normalized intertwining operators

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCocycleStatement` states
two properties of a family `N` of normalized global intertwining operators of Kazhdan and
Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2 and §II.1, pp. 111–113) for the
Borel Eisenstein series on their cover of `GL_r(𝔸_K)`. The families are those of
`IsKPNormalizedIntertwiningFamily` (module
`Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement`, whose page explains
the data and the notation used below).

The module has four `Prop`-valued definitions in the namespace `Langlands.KazhdanPatterson`:

- `KPNormalizedIntertwiningSimpleDivisorProperties` and `KPNormalizedIntertwiningCocycleProperties`,
  for a cover given by restricted-product cocycle data `D` with a lift `σ` of the rational points;
- `KPNormalizedIntertwiningSimpleDivisorStatement` and `KPNormalizedIntertwiningCocycleStatement`,
  which assert the two properties for the cover of Kazhdan and Patterson built from their Hilbert
  symbol (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with its rational splitting
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
  `ε : μ_n(K) →* ℂˣ`). Their binders are those of `KPNormalizedIntertwiningDivisorStatement`.

This file does not prove them. The module
`Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningDivisorReduction` proves that the two
statements together imply `KPNormalizedIntertwiningDivisorStatement`.

## Notation

As in `KPNormalizedIntertwiningOperatorStatement`: `μ` is an additive Haar measure on `𝔸_K` with
`meas(𝔸_K / K) = 1` (`IsCovolumeOneAdeleHaar`), `N` satisfies
`IsKPNormalizedIntertwiningFamily μ N`, `ω` is a quasicharacter of `kpPowerCenterPreimage D c` with
`IsKPEisensteinCharacter D c σ ε ω` and real exponent `λ` (written `l`,
`IsKPEisensteinExponent D c ω l`), `f ∈ 𝓕₀(ω)` (`kpEisensteinSections`) and `F` is a flat family
through `f` (`IsFlatBorelFamily`). The strip of the exponent `λ` is

`S(λ) = {ν : n⟨λ + Re ν, β⟩ > -1 for every positive root β}`,

written in Lean as `n((l m + Re ν m) - (l k + Re ν k)) < 1` for `k < m`. For a permutation `b`
write `bν` for the parameter `(bν)_k = ν_{b⁻¹ k}` (in Lean `fun k => ν (b⁻¹ k)`); its exponent is
`λ ∘ b⁻¹`.

## The definitions

**The simple-root divisor** (`KPNormalizedIntertwiningSimpleDivisorProperties`). Let `α = (i, j)`
be a simple root, that is `j = i + 1` (in Lean `j.val = i.val + 1`), `χ` a Hecke character which
is the root character of `α` for `ω` (`IsKPRootPowerHeckeCharacter D c ω i j χ`) and
`s_α = Equiv.swap i j`. Then at every `ν ∈ S(λ)` on the divisor `χ ‖·‖^{n(νᵢ - νⱼ)} = 1`, that is
`χ(x) ‖x‖^{n(νᵢ - νⱼ)} = 1` for every idele `x`,

`N s_α (F ν) = F ν`.

**The cocycle relation** (`KPNormalizedIntertwiningCocycleProperties`). Let `a` and `b` be
permutations and `ω'` the conjugate of `ω` by the lift `σ(P_b)` of the permutation matrix of `b`
(`IsConjugateCharacter (σ (permGL K b)) ω ω'`, that is `ω'(m) = ω(σ(P_b)⁻¹ m σ(P_b))`). Let
`ν ∈ S(λ)` with `bν ∈ S(λ ∘ b⁻¹)`. Then

1. there is `f' ∈ 𝓕₀(ω')` with `flatBorelFamily f' (bν) = N b (F ν)`: the image `N b (F ν)` is
   the value at `bν` of the flat family through a section for `ω'`;
2. `N (a b) (F ν) = N a (N b (F ν))`.

Item 1 makes item 2 usable repeatedly: it identifies `N b (F ν)` as a flat value to which the
properties of the family `N` (for `ω'`, the exponent `λ ∘ b⁻¹` and the parameter `bν`) apply.
The conventions (the product `a b` acts as `b` first, the conjugation by `σ(P_b)`, the parameter
`bν`, which is `kpWeylParameter b ν`) are those of `KPCoverSmoothIntertwiningCocycle`;
`kpEisensteinWeylCharacter` is a conjugate
`ω'` (`isConjugateCharacter_iff_kpEisensteinWeylCharacter`), and it is admissible with exponent
`λ ∘ b⁻¹` (`IsKPEisensteinCharacter.weyl`, `IsKPEisensteinExponent.weyl`).

## Mathematical background

By `IsKPNormalizedIntertwiningFamily`, the values `N w (F ν)` on `S(λ)` are the normalized
operators `⊗_v I''_{w,v}` of Kazhdan and Patterson (p. 112) at the parameter of `F ν`; the page of
`KPNormalizedIntertwiningOperatorStatement` explains why a family is determined on the strip by the
intertwining integrals. Both properties are therefore statements about these operators.

**The simple-root divisor.** This is the identity on the divisor of Kazhdan and Patterson (p. 113)
for a simple root. On the divisor `s_α` fixes the twisted inducing character `ω|·|^ν`, and
Kazhdan and Patterson show `α_*(⊗_v I''_{s_α,v} f_v) = ⊗_v f_v` through the local isomorphisms
`α_*`: by Lemma I.2.5 (non-archimedean places) and Lemma I.6.2 (archimedean places) the left side
is a positive multiple of the right side, and since `I''_{s_α}` squares to the identity the multiple
is `1`. The property is the case `w = 1`, `j = i + 1` of
`KPNormalizedIntertwiningDivisorProperties`: for `w = 1` the set `N(1)` is empty, so item 2 of
`IsKPNormalizedIntertwiningFamily` gives `N 1 (F ν) = I_1(F ν) = F ν` on the dominant region, hence
on `S(λ)` by holomorphy.

**The cocycle relation.** The local normalized operators satisfy `I''_{ab,v} = I''_{a,v} I''_{b,v}`
for all permutations, with no condition on lengths (Theorem I.2.6 at the non-archimedean places,
Theorem I.6.3 at the archimedean places). Globally, when lengths add the intertwining integrals
satisfy `I_{ab} = I_a I_b` and the inversion sets satisfy `N(ab) = N(b) ⊔ b⁻¹N(a)`, so the
normalizing products of `IsKPNormalizedIntertwiningFamily` multiply as well; the remaining case
`N s_α ∘ N s_α = 1` (at `ν` and then at `s_α ν`) for a simple reflection follows from the
functional equation `M(s_α, s_α ν) M(s_α, ν) = 1` of the continued intertwining integrals, since
the normalizing factors of `s_α` at `ν` and at `s_α ν` are mutually inverse: the root character
of `α` for the conjugate character is `χ⁻¹` and `z_α(s_α ν) = -z_α(ν)`. Item 1 holds because an intertwining operator maps the induced space of `ω|·|^ν` to that
of its conjugate: `N b (F ν)` transforms on the left by `ω'` and the character of `bν`, is invariant
under the rational torus (by the product formula), and is continuous, smooth in the archimedean
directions and of finite level; dividing by the character of `bν` gives `f'`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33). §II.1:
  pp. 110–113 (the operators `I''_{w,v}`, the isomorphism `α_*` and the identity on the divisor);
  §I.2: Lemma I.2.5, Theorem I.2.6; §I.6: Lemma I.6.2, Theorem I.6.3.
