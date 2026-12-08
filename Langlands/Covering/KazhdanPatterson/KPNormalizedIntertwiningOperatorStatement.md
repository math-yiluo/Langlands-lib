# The normalized intertwining operators of Kazhdan and Patterson

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement`
states two properties of the normalized global intertwining operators `N(w) = ⊗_v I''_{w,v}` of
Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, pp. 111–113) for
the Borel Eisenstein series on their cover of `GL_r(𝔸_K)`. It formulates them for an operator
family

`N : Equiv.Perm (Fin r) → (functions on the cover → ℂ) → (functions on the cover → ℂ)`.

The module has five `Prop`-valued definitions in the namespace `Langlands.KazhdanPatterson`:

- `IsKPNormalizedIntertwiningFamily μ N`, for a cover given by restricted-product cocycle data
  and an additive Haar measure `μ` on `𝔸_K`;
- `KPNormalizedIntertwiningExistenceProperties` and `KPNormalizedIntertwiningDivisorProperties`,
  for such a cover;
- `KPNormalizedIntertwiningExistenceStatement` and `KPNormalizedIntertwiningDivisorStatement`,
  which assert the two properties for the cover of Kazhdan and Patterson built from their Hilbert
  symbol (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with its rational splitting
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
  `ε : μ_n(K) →* ℂˣ`). Their binders are those of `KPNormalizedCoefficientDivisorStatement`.

This file does not prove them. The module
`Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction` proves that the two
statements together imply `KPNormalizedCoefficientDivisorStatement`.

## Setting

The data are those of `KPNormalizedIntertwiningCoefficientProperties` (module
`Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientStatement`, whose page
explains them): a quasicharacter `ω` of `kpPowerCenterPreimage D c` with
`IsKPEisensteinCharacter D c σ ε ω` and real exponent `λ` (written `l`,
`IsKPEisensteinExponent D c ω l`), Hecke characters `χ i j` (`i < j`) which are root characters
of `ω` (`IsKPRootPowerHeckeCharacter`), functions `Λ i j`, `Λ' i j` with
`(χ i j).IsCompletedLFunction (Λ i j)` and `(χ i j)⁻¹.IsCompletedLFunction (Λ' i j)`, a
permutation `w`, a section `f ∈ 𝓕₀(ω)` (`kpEisensteinSections`) and a flat family `F` through `f`
(`IsFlatBorelFamily`: `F ν g = ‖t‖^ν f(g)` for every Iwasawa diagonal `t` of the image of `g`).
For a positive root `α = (i, j)` write `z_α(ν) = n(νᵢ - νⱼ)` and

`N(w) = {(i, j) : i < j, w j < w i}`,

written in Lean as `Finset.univ.filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1)`. The strip is

`S(λ) = {ν : n⟨λ + Re ν, β⟩ > -1 for every positive root β}`,

written in Lean as `n((l m + Re ν m) - (l k + Re ν k)) < 1` for `k < m`. The dominant region is
the set of `ν` with `IsKPEisensteinDominant (fun i => l i + (ν i).re)`, that is `λ + Re ν - ρ` in
the open dominant chamber; it is contained in `S(λ)`.

## The definitions

**Families of normalized operators** (`IsKPNormalizedIntertwiningFamily μ N`). For all data as
above and every point `g` of the cover:

1. `ν ↦ N w (F ν) g` is holomorphic on `S(λ)` (`DifferentiableOn ℂ`);
2. at every `ν` of the dominant region at which the values `Λ_α(1 + z_α(ν))` and
   `Λ'_α(1 - z_α(ν))`, `α ∈ N(w)`, are analytic,

   `(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) · I_w(F ν)(g) = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) · N w (F ν) g`,

   where `I_w` is the intertwining integral `borelIntertwiningIntegral` for `μ` and the block
   lifts `kpNumberFieldUnipotentLiftFamily`.

The operator `N w` acts on all functions on the cover, and the inducing character is not an
argument: the conditions constrain `N w` at the functions `F ν`, for every admissible `ω` at once.
No height factor occurs, so `N w (F ν)` is the value of the normalized operator itself, not its
coefficient at parameter `0`.

**Existence** (`KPNormalizedIntertwiningExistenceProperties`). For every additive Haar measure
`μ` on `𝔸_K` with `meas(𝔸_K / K) = 1` (`IsCovolumeOneAdeleHaar`) there is a family `N` with
`IsKPNormalizedIntertwiningFamily μ N`.

**The divisor identity** (`KPNormalizedIntertwiningDivisorProperties`). Let `μ` be such a
measure, `N` a family for `μ`, `α = (i, j)` with `i < j`, `χ` a Hecke character which is the root
character of `α` for `ω`, `s = Equiv.swap i j`, `w` a permutation, `f ∈ 𝓕₀(ω)` and `F` a flat
family through `f`. Then at every `ν ∈ S(λ)` on the divisor `χ ‖·‖^{n(νᵢ - νⱼ)} = 1`, that is
`χ(x) ‖x‖^{n(νᵢ - νⱼ)} = 1` for every idele `x`,

`N (w s) (F ν) = N w (F ν)`.

## Determination of the values

A family is determined on the strip by the intertwining integrals. For fixed data and `g`, the
identity of item 2 determines `N w (F ν) g` at the points of the dominant region where the
`Λ_α(1 + z_α)` and `Λ'_α(1 - z_α)` are analytic and the right-hand product is nonzero; these
points are dense, since a completed Hecke L-function is meromorphic on `ℂ` and does not vanish
identically near any point (`HeckeCharacter.IsCompletedLFunction.not_eventually_eq_zero`). By
continuity the value is determined on the dominant region, and since `S(λ)` is convex, hence
connected, by the identity theorem on `S(λ)`. So both properties concern well-defined quantities:
the existence property asserts that the normalized continuations of the intertwining integrals fit
together into one operator family, and the divisor identity is a statement about these
continuations. The module `KPNormalizedCoefficientDivisorReduction` proves the corresponding
uniqueness for normalized coefficients
(`IsKPNormalizedIntertwiningFamily.heightCharacter_mul_eq`).

## Mathematical background

**Existence.** Kazhdan and Patterson factor the global operator, for a factorizable section
(p. 112), as

`I_w f = ∏_{α > 0, wα < 0} L(‖·‖ ω_α^{-n}) L(‖·‖ ω_α^n)^{-1} ⊗_v I''_{w,v} f_v`,

with the local normalized operators `I''_{w,v}` of p. 112. In the notation above,
`L(‖·‖ ω_α^n)` and `L(‖·‖ ω_α^{-n})` at `ω|·|^ν` are `Λ_α(1 + z_α(ν))` and `Λ'_α(1 - z_α(ν))`.
The operator `⊗_v I''_{w,v}` at the parameter of `F ν` is the value `N w (F ν)`. It is
holomorphic on `S(λ)` by the local analysis (Proposition I.2.3, Proposition I.2.4, Proposition
I.6.1); the page of `KPNormalizedIntertwiningCoefficientStatement` gives the details, together with
the agreement of Tate's completed L-functions with those of Kazhdan and Patterson in the quotients
`Λ'_α(1 - z_α) / Λ_α(1 + z_α)`. The value depends only on the function `F ν`, through the
character of the torus by which it transforms: two descriptions of the same function by different
data (for instance `ω` twisted by `‖·‖^x` and `ν` shifted by `-x`) give the same twisted root
characters, the same values of the completed L-functions in item 2 and the same local operators.
This is why one family `N` serves all `ω`.

**The divisor identity.** On the divisor the reflection `s_α` fixes the twisted inducing
character `ω|·|^ν`. Kazhdan and Patterson show (p. 113, through the isomorphism `α_*` and Lemmas
I.2.5 and I.6.2) that for a simple root the normalized rank-one operator `⊗_v I''_{s,v}` is the
identity there, and with the cocycle relation `I''_{w s} = I''_w I''_s` (Theorems I.2.6 and I.6.3)
this gives `I''_{w s} = I''_w` on the divisor. The page of
`KPNormalizedIntertwiningCoefficientStatement` explains this argument and its extension from
simple to arbitrary positive roots. Since `N w` acts on functions with the inducing character
left implicit, `N w (F ν)` is the same whether `F ν` is read in the induced space of `ω|·|^ν` or
of its `s_α`-conjugate, which are equal on the divisor.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33). §II.1:
  pp. 110–113 (the normalization of `I_w`, the operators `I''_{w,v}`, the isomorphism `α_*` and
  the identity on the divisor); §I.2: Propositions I.2.3 and I.2.4, Lemma I.2.5, Theorem I.2.6;
  §I.6: Proposition I.6.1, Lemma I.6.2, Theorem I.6.3.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26,
  source `tate-1979-number-theoretic-background`: §3.1 and §3.5 for the completed L-functions.
