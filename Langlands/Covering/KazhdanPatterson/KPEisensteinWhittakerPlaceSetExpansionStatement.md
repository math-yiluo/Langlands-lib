# The finite expansion of the Whittaker coefficients of the Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerPlaceSetExpansionStatement`
states the finite expansion of the Whittaker coefficient of the Eisenstein series of Kazhdan and
Patterson in its range of absolute convergence. The setting is the number field cover of
`GL_r(𝔸_K)` built from their Hilbert symbol, as in `KPThetaWhittakerStatement`. For a large finite
set `S` of places and a parameter `ν` of the range of convergence,

  `W(E(f₀_ν)) = ∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} c_ν(η) Λ_S(η, f_ν)`

for every pure tensor `f` spherical outside `S` and the section `f₀` it defines. The coefficients
`c_ν(η)` do not depend on `f`. This is the Eisenstein series analogue of the finite expansion of
the residues in `KPThetaWhittakerFiniteExpansion`, where the expansion has the same shape, with
`W(θ f₀)` and coefficients `c_S(η)`. This file states the expansion and does not prove it.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984). §II.2, p. 120 (PDF p. 87).
  The Whittaker coefficient of `E(·, ω, f₀)` is first unfolded, "using the non-degeneracy of `e`
  and the Bruhat decomposition", into `∫_{N_{+,𝔸}} ē(n) f₀(w₀ n) dn`. In terms of
  `f_* = ⊗ f_{*,v}` it is then the sum over `η ∈ H*_{n,k} Z*_k \ H*_k` of the products over all
  places of the local integrals `∫ ē_v(n) f_{*,v}(η w₀ n) dn`. This is the function `Ψ*(ω, f_*)`,
  "essentially a Dirichlet series in several variables whose coefficients involve Gauss sums".
- §II.2, pp. 118–119 (PDF pp. 85–86): the choice of `S`, the space `V(S)`, the vectors `v_{0,v}`
  and the grouping by the cosets `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` (the coefficient functions `c_S`).
- §II.1, pp. 108–109 (PDF pp. 75–76): the spaces `𝓕₀(ω)` and `𝓕_*(ω_*)`, the relation
  `f₀(g) = ∑ f_*(hg)`, the finite intersection of the rational and factorizable torus subgroups
  modulo `H̃_{n,𝔸} Z̃_𝔸`, and the absolute convergence of the Eisenstein series when `σ(ω) - ρ`
  is in the dominant chamber. Proposition II.1.2 on p. 110 (PDF p. 77) gives the global
  intertwining integral in this range.
- §I.1, Lemma I.1.3, p. 60 (PDF p. 27), gives the support of the normalized spherical vector
  in the canonical unramified principal series. The proof of Lemma I.3.1 on p. 75 (PDF p. 42)
  supplies the local separating vectors.

## Notation

The notation is that of `KPThetaWhittakerFiniteExpansion.md`:

- `G̃_𝔸(S) = kpPlaceSetCover D S`;
- `H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S` and
  `H̃_{*,𝔸}(S) = kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S`;
- `Λ_S(η, f) = kpPlaceSetWhittakerIntegral … μ ψ G̃_𝔸(S) f η`;
- `W(φ) = borelWhittakerCoefficient … ψ φ 1`, the Whittaker coefficient
  `∫_{N(K) \ N(𝔸_K)} φ(n) ψ̄(n) dn`;
- `E(φ) = kpEisensteinSeries D σ φ`, the Eisenstein series `∑_{γ ∈ B(K) \ GL_r(K)} φ(σ(γ) g)`;
- `f_ν = flatBorelFamily (kpNumberFieldAdelicProjection D) f ν`, the flat family through `f`, and
  likewise `f₀_ν`.

`KPPlaceSetTorusCosets D H S` is the type of right cosets `H̃_{*,𝔸}(S) \ H̃_𝔸(S)`, that is, the
quotient of `H̃_𝔸(S)` by the relation `QuotientGroup.rightRel` of the subgroup `H̃_{*,𝔸}(S)`. It is
the index type of the sums in `IsKPThetaWhittakerCoefficientAt` and `KPThetaWhittakerProperties`,
and it unfolds to the same expression (`abbrev`). The representative of a coset `q` is
`(Quotient.out q).1`.

## The statement: `KPEisensteinWhittakerPlaceSetExpansionProperties`

The data are a cover given by `D`, a lift `σ` of the rational points, a character `ε` of the
coefficients, a measure `μ` on `𝔸_K`, and:

- a quasicharacter `ω` with `IsKPEisensteinCharacter` and real exponent `λ`
  (`IsKPEisensteinExponent`);
- a family `H` with `IsKPLocalMaximalAbelianFamily`;
- a quasicharacter `ω'` of `H̃_{*,𝔸}` with `IsKPStarCharacter`;
- a nontrivial continuous character `ψ` of `𝔸_K` trivial on `K`.

The property asserts a finite set `S₀` of places such that for every finite `S ⊇ S₀`:

1. the type `KPPlaceSetTorusCosets D H S` is finite;
2. for every `ν ∈ ℂʳ` with `IsKPEisensteinDominant (λ + Re ν)` (consecutive gaps of `λ + Re ν`
   greater than `1`, the range of absolute convergence of the Eisenstein series) there are
   coefficients `c_ν : KPPlaceSetTorusCosets D H S → ℂ` with the following property. For every
   `f₀ ∈ 𝓕₀(ω)` and every `f ∈ 𝓕_*(ω')` with `f₀(g) = ∑'_t f(σ(t) g)` (as in
   `IsKPThetaWhittakerCoefficientAt`) that satisfies the two conditions (a) and (b) of a pure
   tensor spherical outside `S`,

   `W(E(f₀_ν)) = ∑ᶠ_q c_ν(q) Λ_S((Quotient.out q).1, f_ν)`.

The hypotheses on `(f₀, f)` are those of condition 3 of `IsKPThetaWhittakerCoefficientAt`, in the
same order. The coefficients may depend on `S`, `ν` and all the data, but not on `f₀` and `f`.
No exceptionality of `ω` is assumed.

## Why the statement holds

Let `S₀` contain the places of p. 118 (the archimedean places, the places with `|n|_v < 1`, the
places where `ω'` is nontrivial on `H̃_{*,v} ∩ K_v^*`), the places where `ψ` is ramified, the places
where `H v` does not contain the integral torus lift or the lifted level is not open, and the
places where the component of `σ(w₀)` is not in the lifted level. Then:

- The quotient `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` is the product over `v ∈ S` of the finite quotients
  `H̃_{*,v} \ H̃_v`, since `H̃_v ∩ K_v^* ⊆ H̃_{*,v}` at the places outside `S`. This gives item 1.
- `f₀_ν` is a section of the Eisenstein series in the range of absolute convergence, and the
  unfolding `KPEisensteinWhittakerUnfolding` (proved by `kpEisensteinWhittakerUnfolding`) gives
  `W(E(f₀_ν)) = ∫_{N(𝔸_K)} f₀_ν(σ(w₀)^{-1} ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1}) dY`.
- The product formula gives `f₀_ν(g) = ∑_t f_ν(σ(t) g)`. To integrate this series term by
  term, bound the sum of the absolute values of its summands. Outside `S`, the normalized
  spherical vector is supported on `B̃_{*,v} K_v^*` by Lemma I.1.3. For a fixed Iwasawa
  decomposition of `g`, a nonzero summand therefore fixes the torus coset of `σ(t)` outside
  `S`. Inside `S` there are only finitely many local torus cosets. Each full adelic torus
  coset receives at most
  `[(H*_K H̃_{n,𝔸} Z̃_𝔸) ∩ H̃_{*,𝔸} : H̃_{n,𝔸} Z̃_𝔸]`
  rational classes `t`, by the finite intersection on pp. 108–109. Here `H*_K` is the image
  of the rational torus under `σ`. This gives a bound on the number of nonzero summands
  independent of `g`.
- On those summands the left transformation law bounds `|f_ν(σ(t) g)|` by a constant times
  the positive Iwasawa height weight `‖a(g)‖^{λ + Re ν + ρ}`. Indeed, the nonzero cosets of
  the torus part of `σ(t) g` have representatives supported at `S`, from a fixed finite set.
  The section is bounded on their translates of the compact preimage of the maximal compact
  subgroup. The absolute value of the inducing law on the starred torus is the stated
  height weight, since each element has an `n`th power in `H̃_{n,𝔸} Z̃_𝔸`, and the height
  weight of `σ(t)` is `1` by the product formula. Integrability of the resulting bound at
  `g = σ(w₀)^{-1} ñ(Y)` is the longest-element intertwining integral for the positive
  spherical section of the linear group, the degree-one case of Proposition II.1.2.
  Its convergence uses the strict gap condition `λ_i + Re ν_i - λ_{i+1} - Re ν_{i+1} > 1`.
  This bound gives absolute summability of the translated integrals and justifies
  the exchange by Tonelli and Fubini.
- Write `σ(t)` as the product of its part `η_t ∈ H̃_𝔸(S)` at the places of `S` and its part
  `ζ_t` outside `S`. Write `f` as the product of its factor `f_S` at `S` and its factor `f^S`
  outside `S`, and factor the coordinate Haar measure as `dn_S dn^S` on
  `N(𝔸_S) × N(𝔸^S)`. Outside `S` the factor `f^S` is the product of the `K_v^*`-invariant
  vectors `v_{0,v}` (see `KPThetaWhittakerFiniteExpansion.md`), so the outside integral
  `W^S(t, ν)` is independent of `f`. For each `t`, the bump construction in the proof of
  Lemma I.3.1 gives local factors at the places of `S` with a nonzero inside integral
  at `η_t`. Use a smooth bump at archimedean places and shrink the support to keep the twist
  and additive-character factor near their values at the identity of the unipotent group.
  Absolute integrability of the full product for this tensor gives absolute integrability
  of the fixed outside factor. On `N(∏_{v ∉ S} 𝒪_v)` the outside integrand for
  `Λ_S(η_t, f_ν)` equals `1`. Fubini now gives `m_S⁻¹ W^S(t, ν) Λ_S(η_t, f_ν)` for
  the full term, where
  `m_S = vol_{dn^S}(N(∏_{v ∉ S} 𝒪_v))`.
- For the representative `η_q = (Quotient.out q).1`, write `η_t = h_t η_q` whenever
  `η_t` belongs to `q`, with `h_t ∈ H̃_{*,𝔸}(S)`. Put
  `χ_ν(h) = (ω' δ_B^{1/2})(h) exp ⟨ν, H(h)⟩`. The left transformation law gives
  `Λ_S(η_t, f_ν) = χ_ν(h_t) Λ_S(η_q, f_ν)`. The same bump construction gives a test tensor
  with `Λ_S(η_q, f_ν) ≠ 0` at the fixed `ν`. Applying absolute summability of the
  translated integrals to this tensor proves absolute summability of the weights alone.
  Thus `c_ν(q) = m_S⁻¹ ∑_{t : η_t ∈ q} W^S(t, ν) χ_ν(h_t)`, and the contribution of
  this coset to the series `Ψ*` of p. 120 is `c_ν(q) Λ_S(η_q, f_ν)`.

## The number field form: `KPEisensteinWhittakerPlaceSetExpansionStatement`

`KPEisensteinWhittakerPlaceSetExpansionStatement` asserts
`KPEisensteinWhittakerPlaceSetExpansionProperties` for the cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with its rational lift
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. It is asserted for every injective character
`ε` of `μ_n(K)` and every measure `μ` with `IsCovolumeOneAdeleHaar μ`. The binders are those of
`KPThetaWhittakerExpansionStatement` in
`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion`.

## Related statements

- `KPThetaWhittakerFiniteExpansion`: the finite expansion of the Whittaker coefficients of the
  residues, `IsKPThetaWhittakerCoefficientAt` and `KPThetaWhittakerExpansionStatement`.
- `KPEisensteinWhittakerContinuationStatement`: the meromorphic continuation of `ν ↦ W(Eis ν f)`
  and its normalized limit `a W(θ f)` at an exceptional point. The expansion of the residues at
  `ν = 0` follows from the expansion of the present module by analytic continuation in `ν`. Besides
  that continuation, this uses a separation of the cosets by the integrals `Λ_S` (Lemma I.3.1 at the
  places of `S`) and the holomorphy of `ν ↦ Λ_S(η, f_ν)` on the range of convergence of the local
  Jacquet integrals, which contains both `ν = 0` and the range of the present statement.
