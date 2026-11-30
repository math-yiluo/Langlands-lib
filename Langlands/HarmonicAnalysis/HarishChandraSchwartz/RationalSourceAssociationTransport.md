# The transports of Remarque VII.2.4 at the source compact

Waldspurger (2003), Remarque VII.2.4 (printed p. 320), rewrites the synthesis
`κ` and the Hermitian product on `C^∞(Θ)_inv` as sums over one
representative of each association class, with the coefficient
`c(G|M)^-2 γ(G|M)^-1 |Stab(O, M)|^-1`. The source gives no separate proof:
the terms of associated pairs `(O, P)` and `(sO, P')` are equal because the
normalized operators `°c_{P'|P}(s, ω)` of Lemme V.3.1 (printed p. 295) are
unitary and satisfy `E_{P'}^G(°c_{P'|P}(s, ω) ψ) = E_P^G ψ`, and because
`μ(sω) = μ(ω)` for every `s ∈ W^G` (Lemme V.2.1, printed p. 292).

The Library reduces Remarque VII.2.4 for the actual objects to three
one-orbit propositions (module `RationalSemistandardOrbitIntegralTransport`,
namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSectionComparisonData`)
about a comparison datum `C : WeylSectionComparisonData a ha mu d hG` (the
structure of the module `RationalSemistandardInvariantComparison`).
For a full index `t`, an index `q`, a compact Weyl lift `n : C.Lift t q`,
the target index `C.target t q n` and the smooth comparison of sections
`C.smoothComparison t q n`:

- `C.CoefficientTransportStatement`: for every section `v` and every inducing
  representative `A` of `t`, the coefficient (the function
  `g ↦ (E_P^G v_ω)(g)` given by `SourcePacket.coefficientMap`) of the compared
  section at the orbit point of `C.representative t q n A` equals the
  coefficient of `v` at the orbit point of `A`.
- `C.DensityTransportStatement Q`: if every packet datum `Q x` has the compact
  of `d x.1`, then the density `GlobalForm.componentDensity` of the target at
  the image of every orbit point under the orbit homeomorphism
  `orbitPointComparison t C q n` equals the density of `t` at that point.
- `C.PairingTransportStatement`: if the quotient measures satisfy
  `SourceMeasure.IntrinsicQuotientNormalization a mu d` (mass one on the
  image of the trace of each compact `(d p).compact`), then the target and
  `t` have the same Schur formal degree, and the inverse-formal-degree
  pairing of two compared sections at the orbit point of
  `C.representative t q n A` equals the pairing of the two sections at the
  orbit point of `A`.

This module states each of them in closed form at the normalization of the
source: the special compact and the Levi Haar normalization of the module
`RationalSourceSynthesisInputs` (the differences in the other inputs are
listed below).

The four declarations of this module are in the namespace
`Langlands.HarishChandraSchwartz`. On this page, `WeylSectionComparisonData`,
`SourcePacket.coefficientMap`, `GlobalForm.componentDensity`,
`SourceForm.pairing`, `SourceMeasure.IntrinsicQuotientNormalization`,
`chosenLeviModel` and `LeviModel.sourceQuotientHaar` are relative to
`Langlands.HarishChandraSchwartz.RationalSemistandard`, and
`orbitPointComparison` and `fiberComparison_unique` to its namespace
`WeylSectionComparisonData`; `WeakExpansion.IsSpecialVertexCompact` is
relative to `Langlands.HarishChandraSchwartz`, and
`RenardCartan.splitValuationImage` to `Langlands.Plancherel`. The namespaces
of the declarations named in the Use section are given there.

## The common data

Each statement quantifies over

- a nonarchimedean local field `F` and an affine group scheme `G` of locally
  finite type over `F`, connected reductive (`hG`);
- a maximal split torus `i : S → G` (`hi`) and a generic cocharacter `ν`;
- a compact open subgroup `K` of `G(F)` with `IsCompact K`, forming an Iwasawa
  pair with the minimal standard parabolic subgroup of `ν`, which is the
  compact of a special vertex (`WeakExpansion.IsSpecialVertexCompact ν hi K`:
  apartment data for `i` satisfying the apartment axioms and bounded open
  stabilizers, a special vertex whose compact stabilizer has the special
  compact properties, and `K` equal to that stabilizer);
- split components `a p` of the chosen Levi models of all semistandard
  indices `p`, with the measurable structures on the quotients by the split
  centers, Haar measures `mu p` on these quotients, and compact pictures
  `d p`;
- the equalities `(d p).compact = K` and
  `mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK` for every `p`:
  all compact pictures use `K`, and `mu p` gives mass one to the image of
  the trace of `K` (Waldspurger I.1, printed p. 240);
- every comparison datum `C : WeylSectionComparisonData a ha mu d hG`.

The statements share the special-vertex compact `K` and the normalization
`mu p = sourceQuotientHaar (a p) K hK` of the Levi quotient Haar measures
with the two synthesis targets `RationalSourceSynthesisInverseStatement` and
`RationalSourceProperOrbitSymmetryStatement` of the module
`RationalSourceSynthesisInputs`, but they take fewer inputs:

- only `RationalSourceSynthesisInverseStatement` takes a matrix height `ρ`
  with its closedness (`RationalSourceProperOrbitSymmetryStatement` takes
  none), and the three transports take none;
- both synthesis targets take the finite-index argument
  `hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex`, which
  enters only the orbit measures, and the instances `IsAffine (T p).X.left`
  and `(rationalPoints.map (a p)).range.Normal` on the split components; the
  three transports omit these inputs, which none of their conclusions
  involves.

Both synthesis targets assume that every `mu p` is invariant under
inversion; here only the pairing statement assumes it, because the source
pairing `SourceForm.pairing` in its conclusion is stated for
inversion-invariant measures. The density statement further
quantifies over all packet data `Q t` for the presentations
`C.presentation` with `(Q t).compact = K`.

Quantifying over every `C` is faithful: its field `closedSectionComparison`
makes the extended normalized comparison on every inducing fiber the unique
actual family for the given presentations and normalization
(`WeylSectionComparisonData.fiberComparison_unique`), so `C.smoothComparison`
is the operator `°c_{P'|P}(s, ω)` of V.3 at these data.

## The statements

- `RationalSourceCoefficientTransportStatement`: for all the data above,
  `C.CoefficientTransportStatement`. This is the equality
  `E_{P'}^G(°c_{P'|P}(s, ω) ψ) = E_P^G ψ` of Lemme V.3.1 on the actual
  sections.
- `RationalSourceDensityTransportStatement`: for all the data above and all
  `Q` with `(Q t).compact = K`, `C.DensityTransportStatement Q`. This is
  `μ(sω) = μ(ω)` of Lemme V.2.1 for the actual density.
- `RationalSourcePairingTransportStatement`: for all the data above,
  `C.PairingTransportStatement`. At these data the measures satisfy its
  premise `IntrinsicQuotientNormalization a mu d`; the conclusion is the
  invariance of the formal degree under the Weyl lift and the unitarity of
  `°c_{P'|P}(s, ω)` in Lemme V.3.1, on the actual inverse-formal-degree
  pairing.
- `RationalSourceAssociationTransportStatement` is the conjunction of the
  three.

## Use

In this section, names beginning with `Association.`, `FourierInversion.`
or `SynthesisIsometry.` are relative to the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard`; the other theorems
and statements named here are given by their full names, and names inside
displayed expressions follow the conventions stated above.

`Association.associationFormula_of_transport` (module
`RationalSemistandardAssociationFormula`) proves the association formula
`Association.AssociationFormulaStatement` of Remarque VII.2.4. Besides the
data above with inversion-invariant `mu p`, it is stated for the instances
`IsAffine (T p).X.left` and `(rationalPoints.map (a p)).range.Normal` and
for a finite-index argument `hindex`, with which the orbit integrals of the
wave packets and of the global form are normalized; at the split components
`a p` of the chosen Levi models,
`Langlands.HarishChandraSchwartz.finiteIndex_splitValuationImage_of_isSplitComponent (chosenLeviModel p).reductive (a p) (ha p)`
supplies it. Its hypotheses are a maximal split torus,
`Langlands.GroupScheme.SemistandardSpectralDynamicCoverageStatement`,
`Langlands.GroupScheme.SemistandardSpectralFiberFinitenessStatement`,
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceConstantParabolicIndependenceStatement`,
a generic cocharacter, the special compact properties of the common compact,
the common compact of `d` and `Q`, and the three transports with
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure.IntrinsicQuotientNormalization`.
The three structural statements are proved in the Library
(`Langlands.GroupScheme.semistandardSpectralDynamicCoverage`,
`Langlands.GroupScheme.semistandardSpectralFiberFiniteness`,
`Langlands.HarishChandraSchwartz.RationalSemistandard.sourceConstantParabolicIndependence`),
and at the data above the special compact properties and the quotient
normalization follow from
`Langlands.HarishChandraSchwartz.WeakExpansion.IsSpecialVertexCompact` and
the equalities for `d` and `mu`. The association formula is a premise of
`FourierInversion.characterInversion_of_fourierInversion` (VIII.1 (3) from
(1) and (2)) and of `SynthesisIsometry.synthesisIsometry_iff_association`
(the equivalence of the isometry of Théorème VII.2.5 with its form over
association representatives). `SynthesisIsometry.associationIsometry_of_isometry`
does not take the association formula as a premise: it takes the three
transports, `Langlands.GroupScheme.SemistandardSpectralDynamicCoverageStatement`,
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceConstantParabolicIndependenceStatement`
and the isometry, derives the association formula by
`Association.associationFormula_of_transport` and then applies
`SynthesisIsometry.synthesisIsometry_iff_association`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup `K` and the Haar
  measures normalized by it.
- Lemme V.2.1, printed p. 292: `μ(sω) = μ(ω)` for `s ∈ W^G`.
- V.3 and Lemme V.3.1, printed p. 295: the normalized operators
  `°c_{P'|P}(s, ω)`, their unitarity, and the preservation of `E_P^G`.
- Remarque VII.2.4, printed p. 320: the sums over association classes.
