# The normalized intertwining coefficients of Kazhdan and Patterson

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientStatement`
states two properties of the normalized global intertwining operators `⊗_v I''_{w,v}` of Kazhdan
and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, pp. 111–113) for the Borel
Eisenstein series on their cover of `GL_r(𝔸_K)`. The module has four `Prop`-valued definitions in
the namespace `Langlands.KazhdanPatterson`:

- `KPNormalizedIntertwiningCoefficientProperties` and `KPNormalizedCoefficientDivisorProperties`,
  for a cover given by restricted-product cocycle data;
- `KPNormalizedIntertwiningCoefficientStatement` and `KPNormalizedCoefficientDivisorStatement`,
  which assert them for the cover of Kazhdan and Patterson built from their Hilbert symbol
  (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with its rational splitting
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
  `ε : μ_n(K) →* ℂˣ`).

This file does not prove them.

## Setting

The data are those of `KPNormalizedIntertwiningHolomorphyProperties` and
`KPIntertwiningDivisorPairingProperties` (module
`Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement`, whose page explains them):
an additive Haar measure `μ` on `𝔸_K` with `meas(𝔸_K / K) = 1`, a quasicharacter `ω` of
`kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω` and real exponent `λ`
(written `l`), a permutation `w`, a section `f ∈ 𝓕₀(ω)` (`kpEisensteinSections`) and
continuations `M` of the intertwining integrals `M(w, ν) f`. A continuation is a function
`M : ℂʳ → (cover → ℂ)` with `ν ↦ M ν g` meromorphic with domain of holomorphy `DM` for every `g`
and `I_w (F ν) g = ‖t‖^{wν} M ν g` where `λ + Re ν - ρ` lies in the open dominant chamber, for the
flat family `F` through `f` and the diagonal `t` of an Iwasawa factorization of the image of `g`.

Both properties quantify over Hecke characters `χ i j` (`i < j`) which are root characters of `ω`
(`IsKPRootPowerHeckeCharacter`), and over functions `Λ i j`, `Λ' i j` with
`(χ i j).IsCompletedLFunction (Λ i j)` and `(χ i j)⁻¹.IsCompletedLFunction (Λ' i j)`. For a positive
root `α = (i, j)` write `z_α(ν) = n(νᵢ - νⱼ)`, `ψ_α(ν) = χ_α ‖·‖^{z_α(ν)}` for the root character
of `ω|·|^ν`, and

`N(w) = {(i, j) : i < j, w j < w i}`

for the positive roots made negative by `w`. In the notation of Kazhdan and Patterson,
`L(‖·‖ ω_α^n)` and `L(‖·‖ ω_α^{-n})` at `ω|·|^ν` are `Λ_α(1 + z_α(ν))` and `Λ'_α(1 - z_α(ν))`,
since `‖·‖ ψ_α(ν)^{-1} = χ_α^{-1} ‖·‖^{1 - z_α(ν)}`.

The strip of both properties is

`S(λ) = {ν : n⟨λ + Re ν, β⟩ > -1 for every positive root β}`,

written in Lean as `n((l m + Re ν m) - (l k + Re ν k)) < 1` for `k < m`. It is open and convex
and contains every `ν` with `λ + Re ν` in the closed dominant chamber.

## The two properties

**Normalized coefficients** (`KPNormalizedIntertwiningCoefficientProperties`). For every
continuation `M` of `M(w, ν) f` and every `g` there is a function `h` holomorphic on `S(λ)` with

`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) · M ν g = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) · h ν`

at every `ν ∈ DM ∩ S(λ)` at which these values of the `Λ_α` and `Λ'_α` are analytic. In other
words `M(w, ν) f = (∏_{α ∈ N(w)} Λ'_α(1 - z_α) / Λ_α(1 + z_α)) · h` with `h` holomorphic on the
strip; the identity is written without division because the L-functions may vanish or have poles.
The function `h` is unique on `S(λ)`: the identity determines it on the dense set of points of
`DM ∩ S(λ)` where the right-hand product is analytic and nonzero (a completed Hecke L-function
does not vanish identically near any point, `HeckeCharacter.IsCompletedLFunction.not_eventually_eq_zero`),
and `S(λ)` is connected.

**The divisor identity** (`KPNormalizedCoefficientDivisorProperties`). Let `α = (i, j)`,
`i < j`, `s = Equiv.swap i j`, `M₁`, `M₂` continuations of `M(w, ν) f` and `M(w s, ν) f`, and `g`
a point with Iwasawa diagonal `t`. Let `h₁`, `h₂` be holomorphic on `S(λ)` and satisfy the
identity of the first property for `M₁`, `w` and for `M₂`, `w s` at `g`. Then at every
`ν ∈ S(λ)` on the divisor `ψ_α(ν) = 1`, that is `χ_α(x) ‖x‖^{n(νᵢ - νⱼ)} = 1` for every idele
`x`,

`‖t‖^{wν} h₁(ν) = ‖t‖^{w s ν} h₂(ν)`.

Here `(wν)ₖ = ν(w⁻¹ k)` and `‖t‖^ν = ∏ₖ ‖tₖ‖^{νₖ}` is `borelHeightCharacter`. The hypotheses on
`h₁` and `h₂` determine them by the uniqueness above.

## Mathematical background

**The normalization.** Kazhdan and Patterson write the global operator, for a factorizable section
`f = ⊗_v f_v` (p. 112, first displays), as

`I_w f = ∏_{α > 0, wα < 0} L(‖·‖ ω_α^{-n}) L(‖·‖ ω_α^n)^{-1} ⊗_v I''_{w,v} f_v`,

where (p. 112, third display) the local operator is

`I''_{w,v} f_v = ∏_{α > 0, wα < 0} |n|_v^{-1/2} ε_v(ω_{α,v}^n, e_{0,v}) L_v(‖·‖ ω_{α,v}^n) L_v(ω_{α,v}^n)^{-1} · I_{w,v} f_v`,

the factor `|n|_v^{-1/2}` occurring once for each root inverted by `w`; it is `1` at every place
not dividing `n`, and the product of these factors over all places is `1` by the product
formula, since `n` is an integer. The passage from the
normalization of p. 110 by `L(ω_α^n) / L(‖·‖ ω_α^n)` to this one is the global functional equation
`L(ω_α^n) = ε(ω_α^n) L(‖·‖ ω_α^{-n})` of Hecke and Tate with `ε = ∏_v ε_v`. The local operators
`I''_{w,v}` satisfy the exact cocycle relation `I''_{w₁ w₂} = I''_{w₁} I''_{w₂}` (Theorems I.2.6
and I.6.3, and the remark on p. 112), and `I''_{w,v} f_v` is the vector fixed by the maximal compact
subgroup at almost all places (Proposition I.2.4). The function `h` of the first property is
`ν ↦ (⊗_v I''_{w,v}(ν) f_v)(g)` normalized to parameter `0`.

At a nonarchimedean place, along a reduced decomposition of `w`, each rank-one factor is the
operator of a root `β ∈ N(w)` at the parameter `ψ_β(ν)_v`, whose real exponent is
`n⟨λ + Re ν, β⟩` (so `|ψ_β(ν)_v(ϖ_v)| = q_v^{-n⟨λ + Re ν, β⟩}` at a uniformizer `ϖ_v`). The
unnormalized rank-one operator converges where this real exponent is positive, that is where
`|ψ_β(ν)_v(ϖ_v)| < 1`, and it continues meromorphically with at most the poles of `L_v(ψ_β(ν)_v)`
(Proposition I.2.3 (b)). So after multiplication by `L_v(‖·‖ ψ_β(ν)_v) L_v(ψ_β(ν)_v)^{-1}` it has at
most the poles of `L_v(‖·‖ ψ_β(ν)_v)`; at a finite place these lie where the real exponent equals
`-1`. At an archimedean place the corresponding analysis (Proposition I.6.1 and §I.6) puts the
possible poles of `L_v(‖·‖ ψ_β(ν)_v)` at real exponents at most `-1`. Both kinds of points lie
outside `S(λ)`, where every real exponent `n⟨λ + Re ν, β⟩` exceeds `-1`, and the factors
`ε_v` and `L_v(ψ_β(ν)_v)^{-1}` are entire in `ν`. Hence `⊗_v I''_{w,v}` is holomorphic on `S(λ)`. A general
section of `𝓕₀(ω)` is a finite sum of sections factorizable at the finite places, since it has
finite level, and at the archimedean places the normalized operator acts on smooth vectors.
The measure `μ` with `meas(𝔸_K / K) = 1` makes the global intertwining integral the product of the
local integrals for the self-dual measures.

The completed L-functions here are those of Tate (`HeckeCharacter.IsCompletedLFunction`, with the
archimedean factors of Tate's §3.1). At a real place these agree with the factors of Kazhdan and
Patterson (p. 101). At a complex place Tate's factor `2(2π)^{-s} Γ(s)` is `π^{-1}` times their
factor `(2π)^{1-s} Γ(s)`, for the same presentation of the character. Hence every completed
L-function of Tate is `π^{-r₂}` times the one of Kazhdan and Patterson, where `r₂` is the number of
complex places of `K`, and this constant cancels in each quotient `Λ'_α(1 - z_α) / Λ_α(1 + z_α)`.
So the function `h` of the first property is exactly the normalized coefficient described above
(the value at `g` of `⊗_v I''_{w,v}(ν) f_v`, normalized to parameter `0`), with no change of
constant.

**The divisor identity.** On the divisor `ψ_α(ν) = 1` the reflection `s_α` fixes the twisted
inducing character `ω|·|^ν`, so the two models of the induced space are compared by the
isomorphism `α_*` of p. 113 (built from the local isomorphisms before Lemma I.2.5). For a simple
root `α₀` with reflection `s`, Kazhdan and Patterson prove `α_*((⊗_v I''_{s,v}) f) = f` on the
divisor (p. 113): by Lemmas I.2.5 and I.6.2 the left side is a positive multiple of `f`, and since
`I''_s I''_s = 1` the multiple is one. In terms of parameter-`0` sections this says that the
normalized coefficient of `s` at `ν` is `‖·‖^{ν - sν}` times `f`. By the cocycle relation
`I''_{w s} = I''_w(sν) I''_s(ν)` this gives `‖t‖^{w s ν} h₂(ν) = ‖t‖^{wν} h₁(ν)` on the divisor,
because `s` fixes `λ + Re ν` there (the condition `ψ_α(ν) = 1` forces `⟨λ + Re ν, α⟩ = 0`), so
`sν` lies in the strip for `ω^s` as well.

For a nonsimple positive root `α`, write `s_α = u⁻¹ s_{α₀} u` with `uα = α₀` simple. Near points of
the divisor with `⟨λ + Re ν, β⟩ = 0` for all `β`, every Weyl conjugate of the strip contains the
parameters involved, and the cocycle relation gives
`I''_{s_α}(ν) = I''_{u⁻¹}(s_{α₀} uν) I''_{s_{α₀}}(uν) I''_u(ν)`; the identity for the simple
reflection and `I''_{u⁻¹} I''_u = 1` give the identity for `s_α` there. It extends to all of
`S(λ) ∩ {ψ_α = 1}` by the identity theorem, since this set is convex and the normalized
coefficients are holomorphic on `S(λ)`.

## Use

With the location and order of the poles of the completed Hecke L-functions
(`HeckeCompletedLFunctionPolesStatement`), these two properties give
`KPIntertwiningDivisorPairingStatement`. Write `R_β(ν) = Λ'_β(1 - z_β(ν)) / Λ_β(1 + z_β(ν))`
and suppose `α ∈ N(w)` (otherwise exchange `w` and `w s_α`). Fix a point `ν₀` of the divisor in
`S(λ)` and put `z₀ = z_α(ν₀)` and `δ = z_α(ν) - z₀`. The divisor condition `χ_α ‖·‖^{z₀} = 1`
gives `χ_α = ‖·‖^{-z₀}`, so `Λ_α(s) = ξ_K(s - z₀)` and `Λ'_α(s) = ξ_K(s + z₀)`, where `ξ_K` is
the completed L-function of the trivial character (the completed Dedekind zeta function).
Hence `R_α(ν) = ξ_K(1 - δ) / ξ_K(1 + δ)`, which tends to `-1` as `δ → 0` because `ξ_K` has a
simple pole at `1`. Consider the points `ν` near `ν₀` at which the factors `Λ_β(1 + z_β(ν))` and
`Λ'_β(1 - z_β(ν))` of all positive roots `β ≠ α` are finite and nonzero; points of the divisor
with this property accumulate at `ν₀`. At such a point of the divisor, `ψ_{s_α β} = ψ_β` for every
root `β`, so `R_{s_α β} = R_β` for the roots of `N(w) ∖ {α}` kept positive by `s_α`, which
`s_α` maps onto the corresponding roots of `N(w s_α)`; and the roots of `N(s_α) ∖ {α}` come in
pairs `β`, `-s_α β` with reciprocal ratios. Hence `∏_{N(w s_α)} R_β = ∏_{N(w) ∖ {α}} R_β` there.
Multiplying the first identity for `w` by `δ` and letting `δ → 0` transversally to the divisor
replaces `R_α` by `-1`, so the two coefficients of the target are `-∏_{N(w)∖{α}} R_β · h₁` and
`∏_{N(w s_α)} R_β · h₂` at such points; by the second property their height-weighted sum
vanishes. The identity of the analytic representatives then extends to `ν₀` by continuity along
the divisor. The first property with `ν₀` in the closed positive chamber, together with the global
functional equation, also gives `KPNormalizedIntertwiningHolomorphyStatement`, since the closed
chamber lies in `S(λ)`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33). §II.1: p. 110,
  the Grössencharacters `ω_α^n` and the normalization of `I_w`; pp. 111–112, the functional
  equation of Hecke–Tate, the operators `I''_{w,v}` and their cocycle relation; pp. 112–113, the
  singularities of the normalized constant term, the isomorphism `α_*` and the identity
  `α_*((⊗_v I''_{s,v}) f) = f`. §I.2: Proposition I.2.3, Proposition I.2.4, Lemma I.2.5 and
  Theorem I.2.6; §I.6: Lemma I.6.2 and Theorem I.6.3.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26,
  source `tate-1979-number-theoretic-background`: §3.1 and §3.5 for the completed L-functions and
  their functional equation.
