# The fibre identity at an added place

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreStatement` states the
local identity of Kazhdan and Patterson, *Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62
(1985), p. 419, from which the one-place step `KPThetaWhittakerPlaceStepStatement` of the
coefficient functions follows (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119).
The file states the property and does not prove it. The module
`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepReduction` proves
`KPThetaWhittakerPlaceFibreStatement → KPThetaWhittakerPlaceStepStatement`.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*, §II.2, p. 119 (PDF p. 86): the coefficient functions
  `c_S`, the vectors `v_{0,v}` and the relations `(*)`. §I.4, pp. 85–87: Theorem I.4.2, the value
  of the Whittaker functional `Λ(c)` on the translates of the spherical vector, for `c`
  satisfying the relations `(*)`. §I.2: Proposition I.2.4.
- Kazhdan–Patterson, *Corrections to: Metaplectic forms*, p. 419: the corrected relation
  `∑_{η_v ∈ H̃_{*,v} \ H̃_v} c_{S ∪ {v}}(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = c_{S ∪ {v}}(η × 1) T_v`,
  where `T_v = (1 − q_v⁻²) ⋯ (1 − q_v^{-r}) / (1 − q_v⁻¹)^{r−1}`, obtained from Theorem I.4.2 and
  Proposition I.2.4.

The Lean statement is derived from this relation, not quoted: it is the relation multiplied by the
Jacquet integral `Λ_S(η, f)`, with the local pairing `⟨λ_{η_v}, v_{0,v}⟩` replaced by the global
Jacquet integral at `S ∪ {v}` of a function spherical outside `S`. See "Relation to the source".

## Notation

The notation is that of `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion` and
`KPThetaWhittakerPlaceStepStatement`:

- `H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S` and `H̃_v = kpLocalTorusPreimage D v`;
- `H v` is the local maximal abelian subgroup of the family `H`
  (`IsKPLocalMaximalAbelianFamily D H`), and `H̃_{*,𝔸} = kpAdelicLocalProduct D H`;
- `ι_v = D.localEmbedding v` is the embedding of the local cover at `v` in the adelic cover;
- `Λ_T(y, f) = kpPlaceSetWhittakerIntegral U μ ψ (kpPlaceSetCover D T) f y` is the Jacquet
  integral of `f` at `y` over the unipotent elements of `G̃_𝔸(T)`, with
  `U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` and the adelic topology
  `D.adelicTopology`;
- coefficient functions at `T` are the functions `c` with
  `IsKPThetaWhittakerCoefficientAt … T c`;
- `T_v = kpWhittakerCorrection r {v}`;
- a function `f` with `IsKPSphericalPureTensorOutside D S f` (from
  `KPPlaceSetWhittakerSeparationStatement`) is a pure tensor `f(x) = ∏_w F_w(x_w)` with `F_w = 1` on
  the lifted level at every `w ∉ S`, and is right invariant under `D.liftedLevelAway S`.

## `KPThetaWhittakerPlaceFibreProperties`

The data and hypotheses are those of `KPThetaWhittakerCompatibilityProperties` and of
`KPThetaWhittakerPlaceStepProperties` (an exceptional quasicharacter `ω` with exponent `l`, root
characters and their completed L-functions, the continued Eisenstein series `Eis` with a residue
`θ`, the family `H`, the character `ω'` of `H̃_{*,𝔸}` and the character `ψ`). The property asserts
a finite set `S₀` of places such that for every finite `S ⊇ S₀`, every place `v ∉ S`, every
coefficient function `c'` at `S ∪ {v}`, every `f ∈ 𝓕_*(ω')` with
`IsKPSphericalPureTensorOutside D S f` and every `η ∈ H̃_𝔸(S)`,

`∑_{u ∈ H v \ H̃_v} c'(η ι_v(u)) Λ_{S ∪ {v}}(η ι_v(u), f) = T_v c'(η) Λ_S(η, f)`.

The sum is the finite sum `∑ᶠ` over the right cosets `H v u` of `H v` in `H̃_v`
(`Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v)))`), each
evaluated at its representative `Quotient.out`. By `finite_kpLocalTorusCosets` in
`KPPlaceSetTorusCosets` this coset space is finite. The set `S ∪ {v}` is `insert v S` and `ι_v`
uses decidable equality of places; both are formed with classical decidability (`open Classical`).

`KPThetaWhittakerPlaceFibreStatement` asserts the property on the number field cover of
`KPThetaWhittakerStatement`, with the data and quantifiers of
`KPThetaWhittakerCompatibilityStatement` and `KPThetaWhittakerPlaceStepStatement`.

## Relation to the source

The elements `η ι_v(u)`, for `η ∈ H̃_𝔸(S)` and `u ∈ H̃_v`, are the elements written `η × η_v` in
the Corrections, and the cosets `H v u` are the cosets `H̃_{*,v} η_v`. For `v` outside a large
finite set and `f` spherical outside `S`, the Jacquet integral at `S ∪ {v}` is expected to split as

`Λ_{S ∪ {v}}(η ι_v(u), f) = Λ_S(η, f) ⟨λ_u, v_{0,v}⟩`,

the second factor the local Jacquet integral over `N(K_v)` of the spherical vector, as in step 2
of "Why the property is expected to hold" in `KPThetaWhittakerPlaceStepStatement.md`. Multiplying
the relation of the Corrections by `Λ_S(η, f)` gives the identity above. The identity is stated for
every coefficient function `c'` at `S ∪ {v}` and every single `η`, not only after summation over
`H̃_{*,𝔸}(S) \ H̃_𝔸(S)` as in `KPThetaWhittakerPlaceStepProperties`. It is expected because the
relations `(*)` at `v`, the hypotheses of Theorem I.4.2, hold for the coefficient functions of the
theta representation, and for `S ⊇ S₀` the expansion determines the coefficient function on
`H̃_𝔸(S ∪ {v})` (the separation of Lemma I.3.1, p. 74, stated globally in
`KPPlaceSetWhittakerSeparationStatement`). This file does not prove the splitting, the relations
or the uniqueness.
