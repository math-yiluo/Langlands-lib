# Basic properties of the Kazhdan–Patterson section average

The module `Langlands.Covering.KazhdanPatterson.KPSectionAverageBasics` proves general properties
of the section average `kpSectionAverage` of
`Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction`. In *Metaplectic forms*
(Publ. Math. IHÉS 59 (1984), §II.1, pp. 107–109), Kazhdan and Patterson average an
Eisenstein section `f₀` by

`f_*(g) = ∫_{C \ H̃_{*,𝔸}} (ω_*(h) μ_𝔸(h))⁻¹ f₀(h g) dh`,

where `C = H̃_{n,𝔸} Z̃_𝔸` and `μ_𝔸 = δ_B^{1/2}`. Put `S = H*_k C`. The section has
left law `ω₀ μ_𝔸` on `S`, and `ω₀` agrees with `ω_*` on `S ∩ H̃_{*,𝔸}`. The
weighted integrand therefore descends to `H̃_{*,𝔸} / (S ∩ H̃_{*,𝔸})`. The Library
average on this quotient agrees with the displayed average when its measure is
the pushforward of the invariant probability measure on `C \ H̃_{*,𝔸}`.

The module works in the generality of the definition. `E` is a group with a homomorphism
`p : E →* AdelicGL K r` for a number field `K`; `H` and `S` are subgroups of `E` with `H` inside
the preimage `borelPreimage p` of the standard Borel subgroup (`hB`); `χ : H →* ℂˣ` is a
character; `μ` is a measure on `H ⧸ S.subgroupOf H`. The average is

`kpSectionAverage p H S hB χ μ f g = ∫ (χ(h) δ_B^{1/2}(h))⁻¹ f(h g) dμ(q)`,

where `h = kpCosetRepresentative H S q` is the representative of the coset `q` chosen by
`Quotient.out`, and `δ_B^{1/2}` is `borelHalfModulus p`. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

## Right translations

- `kpSectionAverage_comp_mul_right` (theorem): the average of `y ↦ f(y x)` at `g` is the average
  of `f` at `g x`. The proof unfolds the definitions and reassociates the products.

## The factor `χ δ_B^{1/2}`

- `kpSectionFactor p H hB χ h`: the complex number `χ(h) δ_B^{1/2}(h)`, for `h ∈ H`.
- `kpSectionFactor_apply` (theorem): the defining formula.
- `kpSectionFactor_mul` (theorem): the factor is multiplicative on `H`, because `χ` and
  `borelHalfModulus p` are homomorphisms.
- `kpSectionFactor_ne_zero` (theorem): the factor is never zero, being a product of two units.
- `continuous_kpSectionFactor` (theorem): the factor is continuous on `H` when `χ` and
  `h ↦ δ_B^{1/2}(h)` are.

## Independence of the representative and the law under `H`

The following results assume that `H` is commutative and that
`f(s e) = χ(s) δ_B^{1/2}(s) f(e)` for all `s ∈ S ∩ H` and `e ∈ E` (the hypothesis `hf`).

- `kpSectionAverageIntegrand_mk` (theorem): the integrand at the coset of any `h ∈ H` equals
  `(χ(h) δ_B^{1/2}(h))⁻¹ f(h g)`. Proof: the chosen representative is `h₀ = s h` with
  `s = h⁻¹ h₀ ∈ S ∩ H` (commutativity of `H` gives `h⁻¹ h₀ h = h₀`); the factor of `s` produced by
  `hf` cancels against the factor of `s` in `kpSectionFactor (s h)`.
- `kpSectionAverageIntegrand_mul_left` (theorem): for `h' ∈ H`, the integrand at `h' g` and the
  coset `q` is `χ(h') δ_B^{1/2}(h')` times the integrand at `g` and the coset `h' • q`. It follows
  from the previous theorem applied to the representatives `h` and `h' h`, using `h h' = h' h`.
- `kpSectionAverage_mul_left` (theorem): when the action of `H` on the quotient is measurable and
  `μ` is invariant under it (`MeasurableConstSMul`, `SMulInvariantMeasure`), the average satisfies
  `f_*(h' g) = χ(h') δ_B^{1/2}(h') f_*(g)` for `h' ∈ H`. The proof combines the previous theorem
  with `integral_smul_eq_self`.

## Invariance under conjugated elements

- `kpSectionAverageIntegrand_conj_mul` and `kpSectionAverage_conj_mul` (theorems): if `f` is left
  invariant under every element of a set `N`, and `h u h⁻¹ ∈ N` for every `h ∈ H`, then the
  integrand, and hence the average, take the same value at `u g` as at `g`. The proof writes
  `h u g = (h u h⁻¹)(h g)`. This is the form used for the lifts of the unipotent radicals, which
  the elements of the torus preimage normalize.

## Continuity and integrability

Here `E` is a topological group.

- `continuous_kpSectionAverageIntegrand` (theorem): under the hypotheses of
  `kpSectionAverageIntegrand_mk`, if `f`, `χ` and `h ↦ δ_B^{1/2}(h)` are continuous, then the
  integrand is continuous on the quotient `H ⧸ S.subgroupOf H`. The proof composes with the
  quotient map, a quotient map of topological spaces (`QuotientGroup.isQuotientMap_mk`), and
  identifies the composite with the continuous function `h ↦ (χ(h) δ_B^{1/2}(h))⁻¹ f(h g)`.
- `integrable_kpSectionAverageIntegrand` (theorem): when moreover the quotient is compact and
  carries its Borel σ-algebra, the integrand is integrable for every finite measure, as a
  continuous function with compact support.
