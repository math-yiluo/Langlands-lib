# The descent of Harish-Chandra's compact Cartan formula from `G⁰` to `H`

`Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement`

## Purpose

Harish-Chandra's character formula for the discrete series on the regular elements of a
compact Cartan subgroup (*Discrete series II*, Acta Math. 116 (1966), §41, Theorem 16,
printed p. 96; Knapp 1986, Theorem 12.7, p. 436) is used here only through the Library's
formula predicate `IsDiscreteSeriesCharacterFormula`
(`Langlands.Representation.RealReductive.DiscreteSeriesParameter`), together with the
parameter predicates `IsHarishChandraParameter`, `IsRegularParameter` and
`IsInfinitesimalCharacterOfParameter`. The theorem itself, for a linear real reductive group
of inner type with connected `⁰G`, evaluated on `⁰G` with respect to a compact Cartan
subalgebra of the Lie algebra of `⁰G`, is not a hypothesis or a conclusion of this file; the
three statements below are what is needed to pass from such a formula, once it is available
for the identity component, to the Harris form.

The Harris similitude group `harrisSimilitude D C` does not fit that form directly: its split
component is nontrivial, and its group `⁰G = normOne σ` can be disconnected. Passing to its
identity component `R° = (harrisSimilitude D C).identityComponent` supplies the hypotheses:
`R°` is of inner type, and its group `⁰G°` is connected and is the multiplier-one group
`H = ker ν` (`Langlands.Representation.RealReductive.Bridge.SimilitudeIdentityComponent`).
The split component of `R°` acts on the representations considered here by a character,
which the transfer statement below provides.

The form of the formula needed on the Harris side is
`HarrisMultiplierOneCompactCartanCharacterExistenceStatement D C`
(`Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterReduction`):
for an irreducible `(𝔤, K)`-summand `S` of a Harris discrete series `P`, a Harish-Chandra
parameter `lam : I → Fin n → ℝ` with distinct entries in each block and
`lam τ c - ((n - 1)/2 - c)` integral, the action of the Gelfand central elements of each block
`τ` on `S` by the lower Verma central character of the weight `lam τ + ρ`,
`ρ_c = (n - 1)/2 - c` (that is, of `c ↦ lam τ c - c + (n - 1)/2`), and a regular character
function of the multiplier-one action on the Hilbert closure of `S` given at regular diagonal
elements by Harish-Chandra's formula in diagonal coordinates.

This file states the three steps that carry the formula for `R°` (applied to the action of
`G⁰` on the closure of `S`, with the diagonal torus as compact Cartan subalgebra) over to
that Harris form. The objects they use are defined in
`Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentData`:
`π = harrisIdentityComponentRepresentation` (the action of `G⁰` on the closure `W` of `S`),
`δ = harrisIdentityComponentZeroRepresentation` (its restriction to `⁰G°`),
`μ₀ = harrisIdentityComponentZeroMeasure D C μ` (the Haar measure on `⁰G°` transported from
`H`), `𝔱 = harrisIdentityComponentTorus D C` (the diagonal torus in the Lie algebra of
`S° = R°.zeroReductive`) and `IsHarrisTorusWeight` (a linear form on `𝔱` given by a coordinate
weight). The file states the three steps and proves none of them.

## The statements

The real places `I = E →+* ℝ` carry the instance `Fintype.ofFinite`, `A` the instance
`Module.Finite ℚ A` of `D.finite_rat`, and `H` and `⁰G°` their Borel σ-algebras, as in
`HarrisMultiplierOneCompactCartanCharacterExistenceStatement`.

### `HarrisIdentityComponentTransferStatement D C`

For a character `χ` of the centre, a Haar measure `μ` on the norm-one section, a Harris
discrete series `P` (`P.IsDiscreteSeries μ`) with central character `χ⁻¹`, and an irreducible
`(𝔤, K∞)`-submodule `S` of its compact-finite vectors:

1. `π` is topologically irreducible (`HilbertRepresentation.IsIrreducible`);
2. `π` is a discrete series of `R°` for `μ₀` (`IsDiscreteSeries`: unitary on `⁰G°` with
   square-integrable `K`-finite coefficients);
3. there is a continuous character `η` of the split component of `R°` with `π(a) = η(a)⁻¹`;
4. for every regular character function `Θ` of `π` on `⁰G°` with respect to `η` and `μ₀`
   (`IsRegularCharacterFunction`), the function `g ↦ Θ(g)` on `H`, read through `⁰G° ≃ H`, is a
   regular character function of the multiplier-one action `harrisSummandAction` for the
   Harris test functions supported on `ν = 1` (`IsMultiplierOneRegularCharacter`).

Mathematical content: the stabilizer `K∞` has positive multiplier, so it lies in
`G⁰ = ℝ_{>0} · H`, and the closure of an irreducible `(𝔤, K∞)`-module of a unitary
representation is irreducible; `K`-finite vectors of `W` for the maximal compact subgroup of
`R°` are `K∞`-finite, so they lie in `S`, and coefficients square integrable on the norm-one
section are square integrable on its open subgroup `H`; the positive scalars act by `χ⁻¹`, so
`η` is `χ` on them; and a Harris test function supported on `ν = 1`, restricted to `G⁰`, is a
test function of `R°` for `η` with the same restriction to `⁰G° = H`.

### `HarrisIdentityComponentTorusStatement D C`

1. `𝔱` is a compact Cartan subalgebra of the Lie algebra of `S°` (`IsCompactCartan`).
2. For every regular (`IsRegularParameter`) Harish-Chandra parameter (`IsHarishChandraParameter`)
   `λ` on `𝔱` there is `lamH : I → Fin n → ℝ` with `IsHarrisTorusWeight D C λ lamH`, such that
   every block `lamH τ` has distinct entries, `lamH τ c - ((n - 1)/2 - c)` is an integer for
   all `τ, c`, and every function `Θ` on `⁰G°` satisfying Harish-Chandra's formula of
   parameter `λ` on the compact Cartan subgroup of `S°` (`IsDiscreteSeriesCharacterFormula`)
   takes at every `g ∈ H` whose matrices `pointMatrices D C g τ` are diagonal with distinct
   entries `d τ` the value
   `(-1)^(n-1) Σ_{w ∈ W_K} det(w) ξ_{w lamH - δ}(d) / ∏_{α > 0} (1 - ξ_{-α}(d))`,
   written with `harrisSignatureWeylSubgroup`, `harrisWeylSign`, `harrisTorusCharacter`,
   `harrisPositiveHalfSum` and `harrisPositiveRootProduct` exactly as in
   `HarrisMultiplierOneCompactCartanCharacterExistenceStatement`.

Mathematical content: in the Harris charts the hermitian forms are diagonal and the Kottwitz
homomorphism is diagonal, so the diagonal skew-hermitian matrices form a compact Cartan
subalgebra `∏_τ 𝔲(1)^n` of `Lie(H) = ∏_τ 𝔲(p_τ, q_τ)`; its roots are `e_a - e_b`, its
compact roots are those inside a signature block, its compact Weyl group is
`∏_τ S_{p_τ} × S_{q_τ}`, and integral forms on the diagonal torus are the integral coordinate
weights. A regular parameter has distinct coordinates in each block; analytic integrality of
`λ - ρ` gives the integrality of `lamH - ((n - 1)/2 - c)_c`, since any two half sums of
positive systems of `𝔤𝔩_n` differ by an integral weight; and Harish-Chandra's formula on the
diagonal torus becomes the displayed formula, with `q = n - 1` the half dimension of the
symmetric space.

### `HarrisIdentityComponentInfinitesimalCharacterStatement D C`

For a Harris representation `P` unitary on the norm-one section with a central character,
a `(𝔤, K∞)`-stable subspace `S` of its compact-finite vectors, a linear form `λ` on `𝔱` given
by a coordinate weight `lamH`, and a Harish-Chandra module `(ρ, dπ)` of `δ` for `S°`
(`IsHarishChandraModuleOf`) on which the centre of the enveloping algebra acts by a
character `χ'` (through `envelopingAction`) that is the infinitesimal character of `λ` for
the positive roots of `λ` (`IsInfinitesimalCharacterOfParameter`): for every real place `τ`
and every `k`, the Gelfand central element `VermaCentral.gel n k` of the block `τ`
(`harrisUnitaryBlockEnvelopingInclusion`) acts on `S`, through the chart
`(harrisPacketUnitaryPairInclusion D C).lieHom` of the complexified multiplier-one Lie algebra
and the restricted Lie action of `P`, by `VermaShifted.character n` of the weight
`c ↦ lamH τ c - c + (n - 1)/2`.

Mathematical content: the vectors of `S` are smooth and finite for the maximal compact
subgroup of `S°`, so they lie in the Harish-Chandra space of `δ`, where `dπ` is the derivative
of the action and agrees, through the identification of the complexified Lie algebra of `S°`
with `∏_τ 𝔤𝔩_n(ℂ)` given by the Harris chart, with the Lie action of `P`; the central element
then acts on `S` by `χ'` of its image; and by the Harish-Chandra isomorphism the infinitesimal
character of `λ` takes on the Gelfand elements of the block `τ` the values of the lower Verma
central character of `lamH τ + ρ`, `ρ = ((n - 1)/2 - c)_c`.

### `HarrisIdentityComponentDescentStatement D C`

The conjunction of the three statements.

## Use

Suppose Harish-Chandra's compact Cartan formula is available for `R°`, in the form of a
statement about inner-type groups with connected `⁰G` whose conclusion is expressed by
`IsHarishChandraParameter`, `IsRegularParameter`, `IsDiscreteSeriesCharacterFormula` and
`IsInfinitesimalCharacterOfParameter`. Applied to `R°`, with
`hR = isInnerType_harrisIdentityComponent D C`, the connectedness
`connectedSpace_harrisIdentityComponent_zeroGroup D C`, the measure `μ₀`
(`isHaarMeasure_harrisIdentityComponentZeroMeasure`), the subalgebra `𝔱`, the representation
`π` and the split character `η` of the transfer statement, such a formula supplies a
parameter `λ` on `𝔱` with a regular character function `Θ` satisfying the formula of `λ` and a
Harish-Chandra module of `δ` with the infinitesimal character of `λ`. The transfer statement turns `Θ` into a
regular character function on `H`, the torus statement gives `lamH` and the formula in
diagonal coordinates, and the infinitesimal character statement gives the action of the
Gelfand elements: together these are the conclusions of
`HarrisMultiplierOneCompactCartanCharacterExistenceStatement`. This file does not contain
that deduction.
