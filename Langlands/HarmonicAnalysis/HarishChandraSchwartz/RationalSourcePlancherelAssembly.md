# Assembly of the source Plancherel theorems

This module collects in one proposition the Library's statements of the main
theorems of Waldspurger (2003) at the normalization of the source, together
with their specialization and realization for `GL_n`. It also states the
implication that derives the whole collection from two results about wave
packets. It states both and proves neither.

## Names

Both declarations of the module are in the namespace
`Langlands.HarishChandraSchwartz`, and every name on this page is relative to
it, with these exceptions. The names beginning with `SynthesisIsometry.`,
`SynthesisInverse.`, `FourierInversion.`, `Association.`,
`GlobalSynthesis.`, `GlobalForm.` and `WavePacketPairing.`, and the names
`ModularNormalization`, `AllLeviOrbitFiniteness` and `chosenLeviModel`, are
relative to `Langlands.HarishChandraSchwartz.RationalSemistandard`.
`SpecialCompactProperties` is
`Langlands.BruhatTits.SpecialCompact.SpecialCompactProperties`,
`IsSourceCompactAt` is
`Langlands.Plancherel.WaldspurgerSourceNormalization.IsSourceCompactAt`,
`UnitaryOrbitRepresentative` is
`Langlands.Plancherel.UnitaryOrbitRepresentative`, and `IsClosedSubgroup`
and `SemistandardSpectralFiberFinitenessStatement` are in
`Langlands.GroupScheme`. The propositions collected below are stated in
the following modules of `Langlands.HarmonicAnalysis.HarishChandraSchwartz`:

- `RationalSourceSynthesisIsometry`: `RationalSourceSynthesisIsometryStatement`;
- `RationalSourceSynthesisInputs`: `RationalSourceComponentContinuityStatement`,
  `RationalSourceSynthesisInverseStatement` and
  `RationalSourceSynthesisInputsStatement`;
- `RationalSourceSynthesisSurjectivity`:
  `RationalSourceSynthesisSurjectivityStatement`;
- `RationalSourceCharacterInversion`:
  `RationalSourceCharacterInversionStatement`;
- `RationalSourceAssociationTransport`:
  `RationalSourceAssociationTransportStatement`;
- `RationalFixedCoefficientFiniteness`:
  `RationalFixedCoefficientFinitenessStatement`;
- `RationalDiscreteSeriesOrbitFinitenessStatement`:
  `RationalDiscreteSeriesOrbitFinitenessStatement`;
- `GeneralLinearSourcePlancherel`: `GeneralLinearSourcePlancherelStatement`;
- `GeneralLinearSourcePlancherelRealization`:
  `GeneralLinearSourcePlancherelRealizationStatement` and
  `RationalSourceFourierData.PlancherelStatement`.

The module imports the five modules `RationalSourceSynthesisIsometry`,
`RationalSourceSynthesisSurjectivity`, `RationalSourceCharacterInversion`,
`RationalFixedCoefficientFiniteness` and
`GeneralLinearSourcePlancherelRealization`, which import the other modules
whose propositions it uses.

## The collected statement

`RationalSourcePlancherelStatement.{u, uV}` is the conjunction, in this
order, of the following eight propositions, all at the same universes: the
field universe `u` and the universe `uV` of the carriers of the
representations, which are independent.

The first four conjuncts quantify over the same source data: a
nonarchimedean local field `F`; an affine connected reductive group scheme
`G` locally of finite type over `F`; a maximal split torus `i` and a generic
cocharacter `ν` of it; a compact open subgroup `K` of `G(F)` that forms an
Iwasawa pair with the minimal parabolic defined by `ν` and satisfies
`WeakExpansion.IsSpecialVertexCompact`; a matrix representation `ρ` of
positive dimension that is a closed embedding (`IsClosedSubgroup ρ`), whose
height defines the Schwartz space; for every semistandard index `p`, a split
component `a p` of its Levi (with the affineness, normality and measurable
structures displayed in the Lean statements) and a Haar measure `mu p` on
the quotient of the Levi by its split center, invariant under inversion and
equal to `(chosenLeviModel p).sourceQuotientHaar (a p) K hK`, the one giving
mass one to the image of `K ∩ M`; compact pictures `d p`; finite index of
every split valuation image (`hindex`); a Weyl section comparison `C` and
orbit packet data `Q t` for its presentations at every full index `t`; and
the equalities `(d p).compact = K` and `(Q t).compact = K`. The synthesis
`κ` maps the invariant families on `Θ` to the Schwartz space of `ρ`.

1. `RationalSourceSynthesisIsometryStatement`, the first assertion of
   Théorème VII.2.5. At these data it asserts
   `SynthesisIsometry.SynthesisIsometryStatement`, whose own premises are:
   maximality of `i`, the fiber finiteness
   `SemistandardSpectralFiberFinitenessStatement`, genericity of `ν`, the
   special compact properties (`SpecialCompactProperties`) of `K`, the two
   equalities of compacts, the Schwartz membership of the weighted
   synthesis (`GlobalSynthesis.SchwartzMembershipStatement`), that `K` is a
   maximal compact open subgroup fixing a special vertex of an apartment of
   `i` (`IsSourceCompactAt`), the normalization
   `WavePacketPairing.SourceLeviQuotientHaar` at every index, the `L²` weight
   condition (`SquareIntegrableWeight` for the Haar measure of `G(F)` giving
   `K` mass one) and the nonnegativity of the density
   (`GlobalForm.DensityNonnegative`). Under them, for all invariant families
   `ψ'` and `ψ`, the integral pairing of `κ(ψ')` and `κ(ψ)` for the Haar
   measure of `G(F)` giving `K` mass one equals the Hermitian form
   `GlobalForm.invariantGlobalForm ψ' ψ`.
2. `RationalSourceSynthesisInverseStatement`, the second assertion of
   Théorème VII.2.5. At the same data it asserts
   `SynthesisInverse.SynthesisInverseStatement`, whose own premises are those
   of conjunct 1 together with the modular normalization of every index
   (`ModularNormalization`), tempered coefficients of the normalized
   induction to `G` of every irreducible admissible representation of a
   semistandard Levi that is square-integrable modulo its split center
   (`hT`), and the positivity of the real part of the density on a dense
   subset of every orbit (`GlobalForm.DensityPositiveDense`). Under them,
   for every invariant family `ψ`, every full index `t` and every irreducible
   admissible representation `A` of the Levi whose class lies in the orbit
   of `t` (`UnitaryOrbitRepresentative`), the Fourier family of `κ(ψ)` at
   `(t, A)` equals `ψ` at `(t, A)`.
3. `RationalSourceSynthesisSurjectivityStatement`, Théorème VIII.1.1. At
   the same data, given as arguments the Schwartz membership of the weighted
   synthesis, the special compact properties of `K` and the two equalities
   of compacts, it asserts `FourierInversion.SynthesisSurjectivityStatement`:
   `κ` is surjective onto the Schwartz space of `ρ`.
4. `RationalSourceCharacterInversionStatement`, formula VIII.1 (3). At the
   same data, given as arguments the tempered coefficients `hT` (as in
   conjunct 2) and the `L²` weight condition `hsw`, it asserts
   `FourierInversion.CharacterInversionStatement` (module
   `RationalSemistandardCharacterInversion`) with `K` as the compact of the
   coefficients. Its index set is the set `Θ` of the source
   (`RationalSemistandardTheta`, module `RationalSemistandardSpectralFamily`):
   the pairs `(O, P = MU)` of a parabolic subgroup `P` with Levi subgroup
   `M` containing the fixed torus and unipotent radical `U`, and an orbit
   `O` of discrete-series classes of `M` modulo its split center under the
   unitary unramified characters. Two parabolics with the same Levi give
   distinct pairs. For a pair `(O, P = MU)` and a point `ω` of `O`, `d(ω)`
   is the formal degree of `ω` and `θ^G_ω` is the character of the
   normalized induction `I^G_P ω` from the parabolic `P` of that pair. A set
   `R` of association representatives (`Association.Representatives`)
   chooses one pair `(O, P = MU)` in `Θ` in each association class of
   Remarque VII.2.4, as the set `Θ/ass` of the source does. For every
   Schwartz function `f`, every `g ∈ G(F)`, every such `R` and every
   selection of inducing objects on the orbits: the orbit integrand
   `μ(ω) d(ω) θ^G_ω(λ(g) ˇf)` of every pair in `Θ` is integrable for the
   orbit measure, only finitely many association classes have a nonzero
   term, and `f(g)` is the sum, over the pairs `(O, P = MU)` chosen by `R`,
   of `c(G|M)^-2 γ(G|M)^-1 |Stab(O,M)|^-1` times
   `∫_O μ(ω) d(ω) θ^G_ω(λ(g) ˇf) dω`, with `θ^G_ω` induced from the chosen
   `P`. Here `ˇf(x) = f(x^-1)` and `λ(g)h(x) = h(g^-1 x)`. The coefficient
   is the one of the formulas of Remarque VII.2.4
   (`Association.coefficientAtRepresentative`) and stands outside each orbit
   integral, as in the source.
5. `RationalFixedCoefficientFinitenessStatement`: for every nonarchimedean
   local field, affine connected reductive group scheme `G` locally of
   finite type, split component `s` with image `A_G(F)`, Haar measure on
   `G(F)/A_G(F)`, compact open subgroup `H` and continuous unitary character
   `χ` of `A_G(F)` trivial on `A_G(F) ∩ H`, the span of the `H`-bi-invariant
   coefficients of the discrete-series classes with central character `χ`
   and a nonzero `H`-fixed vector is finite dimensional. This is the finite
   dimensionality used in VIII.5 to prove Théorème VIII.1.2.
6. `RationalDiscreteSeriesOrbitFinitenessStatement`, Théorème VIII.1.2: for
   the same groups and split components, every Haar measure on
   `G(F)/A_G(F)` and every compact open subgroup `H`, the set of orbits of
   discrete-series classes under the unitary unramified characters that
   have a nonzero `H`-fixed vector is finite.
7. `GeneralLinearSourcePlancherelStatement`: for every nonarchimedean local
   field `F`, every `n`, the diagonal torus of `GL_n`, every cocharacter `ν`
   of it with strictly decreasing coordinates and the open subgroup
   `K = GL_n(𝒪_F)`: `K` is compact, forms an Iwasawa pair with the minimal
   parabolic, has the special compact properties and satisfies
   `WeakExpansion.IsSpecialVertexCompact`; and for every choice of the
   remaining source data of conjuncts 1–4 at this `K` (matrix
   representation, split components, normalized measures, compact pictures
   with compact `K`, `hindex`, `C` and packet data with compact `K`), the
   propositions `SynthesisIsometry.SynthesisIsometryStatement` and
   `SynthesisInverse.SynthesisInverseStatement` hold (each under its own
   premises, as in conjuncts 1 and 2), there is a Schwartz membership of
   the weighted synthesis with which
   `FourierInversion.SynthesisSurjectivityStatement` holds, and there are
   `hT` and `hsw` with which `FourierInversion.CharacterInversionStatement`
   holds, as in conjunct 4.
8. `GeneralLinearSourcePlancherelRealizationStatement`: for every
   nonarchimedean local field `F`, every `n` and every cocharacter `ν` of
   the diagonal torus of `GL_n` with strictly decreasing coordinates, there
   are source data `s : RationalSourceFourierData` for `GL_n` whose torus is
   the diagonal torus, whose cocharacter is `ν` and whose compact is
   `GL_n(𝒪_F)`, satisfying `WeakExpansion.IsSpecialVertexCompact`, such that
   the local form of Théorème VIII.1.2
   (`RationalLocalDiscreteSeriesOrbitFinitenessStatement`) holds for `GL_n`
   and `RationalSourceFourierData.PlancherelStatement s` holds. The record
   `s` carries a closed matrix representation of positive dimension whose
   height subgroup contains the compact, split components of the Levis,
   inversion-invariant Haar measures on the Levi quotients, compact
   pictures, modular normalizations, `hT`, `hsw`, `C`, `hindex`, packet
   data, a Schwartz membership witness, the special compact properties, the
   equalities of compacts, `IsSourceCompactAt` and
   `WavePacketPairing.SourceLeviQuotientHaar` (the quotient Haar measures
   give mass one to the images of the traces of the compact on the Levis).
   `PlancherelStatement s` asserts, for the synthesis `κ` at `s`: `κ` is
   bijective; the integral pairing of `κ(ψ')` and `κ(ψ)` for the Haar
   measure giving the compact mass one equals
   `GlobalForm.invariantGlobalForm ψ' ψ`; the Fourier family of `κ(ψ)` is
   `ψ`; `FourierInversion.FourierInversionStatement` (VIII.1 (1)
   and (2)) and `FourierInversion.CharacterInversionStatement` (VIII.1 (3),
   as in conjunct 4) hold at `s`; the local orbit finiteness holds for every
   representing model of every semistandard Levi (`AllLeviOrbitFiniteness`);
   and for every compact open subgroup `H` the set `Θ^H` of VIII.1
   (`rationalSemistandardThetaFixed`) of the pairs `(O, P)` in `Θ` such that
   `I^G_P ω` has a nonzero `H`-fixed vector for some `ω ∈ O` is finite.

Each conjunct keeps its own data and premises; the conjunction adds none.

## The reduction

`RationalSourcePlancherelReductionStatement` is the implication

```
RationalSourceComponentContinuityStatement →
  RationalSourceSynthesisInverseStatement →
    RationalSourcePlancherelStatement
```

Its first hypothesis is the continuity of the wave-packet map of
Proposition VI.3.1. It quantifies over the source data of conjuncts 1–4,
with arbitrary cocharacter presentations `rs` of the indices in place of
the Weyl section comparison, and asserts
`GlobalSynthesis.ComponentContinuityStatement`: if `i` is maximal, `ν` is
generic, `K` has the special compact properties and the compacts of the
pictures and of the packet data equal `K`, then for every full index `t`
there is a continuous complex-linear map from the orbit-section space of
`t` to the Schwartz space of `ρ` whose value at every section is the
component wave packet of that section. Its second hypothesis is the inverse
identity of Théorème VII.2.5, which is also the second conjunct of the
conclusion.

The hypotheses are fewer than those of the reductions stated in
`RationalSourceSynthesisSurjectivity` and `RationalSourceCharacterInversion`.
Their hypotheses `RationalSourceSynthesisInputsStatement` and
`RationalSourceAssociationTransportStatement` also contain the proper packet
integrability of Lemme VI.2.2, the proper orbit symmetry of Remarque
VIII.2.2 and the three one-orbit transports of Remarque VII.2.4. These five
statements are not hypotheses here; the Library proves them
(`rationalSourceProperPacketIntegrability`,
`rationalSourceProperOrbitSymmetry`, `rationalSourceCoefficientTransport`,
`rationalSourceDensityTransport` and `rationalSourcePairingTransport`).
The conclusion also contains the fixed-coefficient finiteness and the orbit
finiteness, which none of those reductions concludes. The module
`RationalFixedCoefficientFiniteness` proves that the former implies the
latter (`RationalFixedCoefficientFinitenessStatement.orbitFiniteness`).

## Origin

The source proves Théorème VII.2.5 in VII.2 from Propositions VII.2.1,
VII.2.2, Corollaire VII.2.3 and Lemme VII.1.4, and proves Théorèmes VIII.1.1
and VIII.1.2 together by induction on the semisimple rank (VIII.1, printed
pp. 320–321), completing the induction in VIII.5 (printed pp. 331–332) with
Proposition VIII.4.1 and Théorème VIII.4.2. All these results are stated at
one special maximal compact subgroup and the Haar measures it normalizes
(I.1, printed p. 240), and Proposition VI.3.1 (printed p. 302) is the
construction of the wave-packet map into the Schwartz space. The collection
and the reduction to the two wave-packet results are derived from this
structure of the source, which does not state them separately. For `GL_n`
with the diagonal torus, `GL_n(𝒪_F)` is such a compact subgroup.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup and the
  normalization of the Haar measures.
- Lemme VI.2.2, printed p. 298, and Proposition VI.3.1, printed p. 302.
- VII.1, printed pp. 313–314: `θ^G_ω` is the character of `π = I^G_P ω`,
  and Lemme VII.1.1 (iii).
- Remarque VII.2.4 and Théorème VII.2.5, printed p. 320: association of
  pairs `(O, P = MU)` of `Θ`, the set `Θ/ass` of representatives and
  `Stab(O,M)`.
- VIII.1, printed pp. 320–321: Théorème VIII.1.1, the assertions (1)–(3),
  Théorème VIII.1.2 and Remarque VIII.1.3.
- Remarque VIII.2.2, printed p. 322.
- Proposition VIII.4.1 and Théorème VIII.4.2, printed pp. 327–331, and
  VIII.5, printed pp. 331–332.
