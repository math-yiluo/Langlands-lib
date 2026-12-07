# The L-normalized continued intertwining integrals of Kazhdan and Patterson

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement` states two
properties of the meromorphically continued intertwining integrals of the Borel Eisenstein series
on the cover of `GL_r(𝔸_K)` of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §II.1, pp. 110–113). They are the two analytic facts about these operators on which the
holomorphy assertion of Theorem II.1.3 rests. The module has four `Prop`-valued definitions in the
namespace `Langlands.KazhdanPatterson`:

- `KPNormalizedIntertwiningHolomorphyProperties` and `KPIntertwiningDivisorPairingProperties`,
  for a cover given by restricted-product cocycle data;
- `KPNormalizedIntertwiningHolomorphyStatement` and `KPIntertwiningDivisorPairingStatement`, which
  assert them for the cover of Kazhdan and Patterson.

This file does not prove them.

## Setting

The data of the two `Properties` are those of `KPEisensteinHolomorphyProperties` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement`): a number field `K`, `n`,
`r`, a coefficient group `A` killed by `n`, restricted-product cocycle data `D` for `GL_r(𝔸_K)`
trivial on the tame integral levels, with the topological hypotheses `hOpen`, `hπ`, a lift `σ` of
`GL_r(K)` over `AdelicGL.rational`, and a character `ε` of `A`. Both `Properties` quantify over:

- an additive Haar measure `μ` on `𝔸_K` with `IsCovolumeOneAdeleHaar μ`, that is
  `meas(𝔸_K / K) = 1`; the intertwining integrals `borelIntertwiningIntegral` are taken for `μ`;
- a quasicharacter `ω` of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`
  and real exponent `λ` (written `l`, `IsKPEisensteinExponent D c ω l`);
- Hecke characters `χ` which are root characters of `ω` (`IsKPRootPowerHeckeCharacter`), that is
  the Grössencharacters `ω_α^n = ω ∘ H_α` of Kazhdan and Patterson (p. 110);
- a permutation `w` and a section `f ∈ 𝓕₀(ω)` (`kpEisensteinSections`);
- continuations of the intertwining integrals of the flat family through `f`.

A continuation `M` of `M(w, ν) f` is a function `M : ℂʳ → (cover → ℂ)` such that
`ν ↦ M ν g` is meromorphic with domain of holomorphy `DM` (`IsMeromorphicOn`) for every `g`, and
such that, where `λ + Re ν - ρ` lies in the open dominant chamber (`IsKPEisensteinDominant`),

`I_w (F ν) g = ‖t‖^{wν} M ν g`,

for the flat family `F` through `f`, the integral `I_w = borelIntertwiningIntegral … μ w` and the
diagonal `t` of an Iwasawa factorization of the image of `g`. Here `(wν)ᵢ = ν(w⁻¹ i)` and
`‖t‖^ν = ∏ᵢ ‖tᵢ‖^{νᵢ}` is `borelHeightCharacter`. This is the comparison of
`KPEisensteinContinuationProperties`. Such an `M` is unique on `DM` for each `g`, because two
meromorphic functions on `ℂʳ` that agree on a nonempty open set agree where both are holomorphic.
So `M ν` is the continued operator `M(w, ν)` applied to `f`, normalized so that its values are
again sections at parameter `0`: the actual value of the continued operator at `g` is
`‖t‖^{wν} M ν g`.

Write `z_α(ν) = n(νᵢ - νⱼ)` for a positive root `α = (i, j)`, `i < j`. The root character of
`ω|·|^ν` at `α` is `ψ_α(ν) = χ_α ‖·‖^{z_α(ν)}`, and Kazhdan and Patterson's `L(ω_α^n)` and
`L(‖·‖ ω_α^n)` at `ω|·|^ν` are `Λ_α(z_α(ν))` and `Λ_α(1 + z_α(ν))`, where `Λ_α` is the completed
L-function (`HeckeCharacter.IsCompletedLFunction`). The set

`N(w) = {(i, j) : i < j, w j < w i}`

is the set of positive roots `α` with `wα < 0` for the action `(wν)ᵢ = ν(w⁻¹ i)`: the root
`e_i - e_j` is sent to `e_{w i} - e_{w j}`. It is in bijection with the coordinates
`permutationInversions r w⁻¹` of the intertwining integral by `(i, j) ↦ (w j, w i)`.

## The two properties

**Normalized holomorphy** (`KPNormalizedIntertwiningHolomorphyProperties`). For every `Λ` with
`(χ i j).IsCompletedLFunction (Λ i j)` and every `ν₀` with `λ + Re ν₀` in the closed dominant
chamber (`l j + Re ν₀ j ≤ l i + Re ν₀ i` for `i < j`), there is a neighbourhood `W` of `ν₀` such
that for every `g` there is a function `h` holomorphic on `W` with

`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) · M ν g = (∏_{α ∈ N(w)} Λ_α(z_α(ν))) · h ν`

at every `ν ∈ W ∩ DM` at which these values of the `Λ_α` are analytic. The neighbourhood does not
depend on `g`. In other words `M(w, ν) f = (∏_{α ∈ N(w)} Λ_α(z_α) / Λ_α(1 + z_α)) · N_w(ν) f`
with `N_w(ν) f` holomorphic near the closed positive chamber; the identity is written without
division because `Λ_α` may vanish.

**Pairing on the divisors** (`KPIntertwiningDivisorPairingProperties`). Let `α = (i, j)`, `i < j`,
`s = Equiv.swap i j`, and let `M₁`, `M₂` be continuations of `M(w, ν) f` and `M(w s, ν) f`. Let
`ν₁` lie on the divisor `ω_α^n = 1`, that is `χ_α(x) ‖x‖^{n(ν₁ i - ν₁ j)} = 1` for every idele
`x`, and satisfy `n⟨λ + Re ν₁, β⟩ > -1` for every positive root `β`. Suppose that at a point `g`
with Iwasawa diagonal `t`, the functions `ν ↦ M₁ ν g` and `ν ↦ M₂ ν g` agree near `ν₁` (at the
points of their domains of holomorphy) with functions `c₁` and `c₂` analytic at `ν₁`. Then

`‖t‖^{wν₁} c₁(ν₁) + ‖t‖^{w s ν₁} c₂(ν₁) = 0`.

The two summands are the values at `ν₁` of the holomorphic germs of the continued intertwining
integrals at `g`.

## Mathematical background

**The normalization.** By Proposition II.1.2 of Kazhdan and Patterson (p. 110) the constant term of
the Eisenstein series is `∑_w I_w f`. For a factorizable section `f = ⊗_v f_v` they write
(p. 110, last display; their `I*_w` there is the resulting global operator on `𝓕_*(ω_*)`)

`I_w f = ∏_{α > 0, wα < 0} L(ω_α^n) L(‖·‖ ω_α^n)^{-1} ⊗_v J_{w,v} f_v`,

where `J_{w,v}` denotes here the L-normalized local operator in their bracket,

`J_{w,v} = ∏_{α > 0, wα < 0} L_v(‖·‖ ω_α^n) L_v(ω_α^n)^{-1} I_{w,v}`,

and by Proposition I.2.4 the factor `J_{w,v} f_v` is the canonical vector fixed by the maximal
compact subgroup at almost all places. The local normalized operators are holomorphic near the
closed positive chamber: at a nonarchimedean place the unnormalized operator converges where
`⟨σ(ω), α⟩ > 0` for the roots involved and has at the boundary at most the poles of `L_v(ω_α^n)`
(Proposition I.2.3), and at an archimedean place the same holds by §I.6. Kazhdan and Patterson use
this on p. 112 when they conclude that the singularities in `Ω₊` of the terms of the normalized
constant term lie on the sets `ω_α^n = ‖·‖` and `ω_α^n = 1`. A general section of `𝓕₀(ω)` is a
finite sum of sections that are factorizable at the finite places, since it has finite level;
at the archimedean places the normalized operator is applied to smooth vectors. The first property
states this normalization for every section and every continuation. The archimedean factors of
`Λ_α` are those of Tate; they differ from those of Kazhdan and Patterson by nonzero constants
(see the page of `KPEisensteinHolomorphyStatement`), which does not affect holomorphy.

**The pairing.** On the divisor `ψ_α(ν) = 1` the reflection `s` fixes the inducing character
`ω|·|^ν` on the centre of the torus, so the two intertwining integrals take values in the same
induced space. For a simple root `α₀` with reflection `s`, Kazhdan and Patterson (p. 113) use
the global comparison `α_s` of the two models of this space. Their identity is
`α_s ((⊗_v I''_{s,v})(⊗_v f_v)) = ⊗_v f_v`. The argument there reduces the global composite
to a positive scalar times the identity using the rank-one comparisons. The cocycle gives
that the scalar squares to one. The local comparisons on pp. 65–66 depend on the chosen masses.

On p. 112, for `ψ = ψ_{α₀}(ν)`, the factorization is
`I_s = (L(‖·‖ ψ^{-1}) / L(‖·‖ ψ)) ⊗_v I''_{s,v}`. The local normalization multiplies
`I_{s,v}` by `|n|_v^{-1/2} ε_v(ψ_v, e_{0,v}) L_v(‖·‖_v ψ_v) L_v(ψ_v)^{-1}`, where `e_{0,v}` is
the local additive character. Its L-factor ratio cancels the spherical scalar
`L_v(ψ_v) / L_v(‖·‖_v ψ_v)` in the unramified linear case with integral mass one
(Proposition I.2.4). The product of `|n|_v^{-1/2}` over the places is one by the product formula.
As `ψ → 1` the quotient
`L(‖·‖ψ^{-1}) / L(‖·‖ψ)` tends to `-1`, because both factors are the same completed Dedekind zeta
function near its pole at `1`, evaluated at `1 - z` and `1 + z` in the transverse variable `z`.
This gives `I_s = -1` on the divisor. The normalization `meas(𝔸_K / K) = 1` enters here: it makes the global intertwining
integral the product of the local integrals for the self-dual measures, and scaling `μ` by `c`
multiplies `I_w` by `c^{|N(w)|}`, which breaks the identity because `|N(w s)| ≠ |N(w)|`. For
`GL₂` over `ℚ`, `n = 1` and the spherical section this is the classical limit
`lim_{z → 0} ξ(1 - z)/ξ(1 + z) = -1`, equivalently `ξ(z)/ξ(1 + z) → -1`, for the completed Riemann
zeta function `ξ(s) = π^{-s/2} Γ(s/2) ζ(s)`. The relation for `w s`
follows from the cocycle relation `I_{w s} = I_w(s ν) I_s(ν)` of the continued operators.

For a nonsimple positive root `α`, choose `u` with `uα = α₀` simple, so
`s_α = u⁻¹ s_{α₀} u`. On the generic part of the divisor where the conjugating operators are
regular, apply the cocycle for `I''` (p. 112 and Theorems I.2.6 and I.6.3) to the parameters
and induced spaces transported by `u`. The inversion sets of `u` and `u⁻¹` omit `α` and `α₀`,
respectively. After the global comparison for the simple reflection, the two conjugating
operators compose to the identity.

For the scalar factor of `I_{s_α}`, extend the notation for root characters by
`ψ_{-β}(ν) = ψ_β(ν)^{-1}`. On `ψ_α(ν) = 1`, reflection in `α` fixes the twisted inducing
character, so `ψ_{-s_α β}(ν) = ψ_β(ν)^{-1}`. Each pair `β`, `-s_α β` in
`N(s_α) ∖ {α}` therefore contributes reciprocal L-ratios
`L(‖·‖ ψ_β^{-1}) / L(‖·‖ ψ_β)` and `L(‖·‖ ψ_β) / L(‖·‖ ψ_β^{-1})`. The remaining
factor is the same ratio for `α`, with limit `-1`.

The cocycle then gives opposition of the two intertwining integrals on the generic part of the
divisor in the strip `n⟨λ + Re ν, β⟩ > -1` for all positive `β`. Where both integrals have
holomorphic germs, their restrictions to the divisor are continuous. Their opposition extends
to such points by density, giving the identity of the height-weighted values in the property.

## Use

Together with the location and order of the poles of the completed Hecke L-functions (Hecke; Tate's
thesis, Main Theorem 4.4.1) and the meromorphic continuation of the Borel constant term as the sum
of the continued intertwining integrals, these two properties give the holomorphy of the
normalized constant term `KPNormalizedConstantTermHolomorphyStatement`: each term
`∏_{α>0} Λ_α(1 + z_α) ‖t‖^{wν} M(w, ν) f` has at most simple poles along the hyperplanes
`ω_α^n = 1` near a point of `Ω₊` off the `T_α`, and the pairing makes the residues of the terms
for `w` and `w s_α` cancel.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33). §II.1: p. 110,
  Proposition II.1.2, the homomorphisms `H_α`, the Grössencharacters `ω_α^n` and the normalized
  operators `I*_w`; p. 111, `Ω₊` and Theorem II.1.3; pp. 111–112, the functional equation of
  Hecke–Tate and the operators `I''_{w,v}` with their cocycle relation; pp. 112–113, the
  singularities of the terms of the normalized constant term and the cancellation of residues.
  §I.2: Proposition I.2.3, Proposition I.2.4, Lemma I.2.5 and Theorem I.2.6; §I.6: Lemma I.6.2
  and Theorem I.6.3.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26,
  source `tate-1979-number-theoretic-background`: §3.1 and §3.5 for the completed L-functions.
