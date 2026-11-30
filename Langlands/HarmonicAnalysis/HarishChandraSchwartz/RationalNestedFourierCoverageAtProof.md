# The normalized cover of the nested Fourier comparison

The theorem `sourceNestedFourierCoverage` proves
`RationalSemistandardParabolicLift.SourceNestedFourierCoverageStatement`.
Write `P = MU` for the outer semistandard parabolic `p` with Levi model
`m`. An inner index and orbit `t = (q, O)` consists of a semistandard
parabolic `q` of `M` for the split torus inherited from the ambient
maximal split torus and a unitary unramified orbit `O` of discrete
series of its Levi `M′`. The proof builds the ambient index and orbit
`s = (r, O′)` and every field of `RationalSemistandardNestedFourierMatch`
at `t` and `s`.

## The ambient index and orbit

`atInheritedTorus` gives the ambient semistandard index `r`, the
parabolic lift `RationalSemistandardParabolicLift p m q r`, and the
decomposition of the radical of `r` as the pointwise product of the
image of the radical of `q` and the radical of `p`. The fields
`leviEquiv` and `radicalEquiv` are the literal point maps
`innerLeviPointsEquiv` and `innerRadicalPointsEquiv` of this lift.

The compact `KM` of `M` is the trace of the ambient compact `K`, and
the two families of split-central quotient Haar measures are the source
normalizations `sourceQuotientHaar` at `K` and at `KM`. Under these
hypotheses `finalLevi_sourceQuotientHaar_map` shows that the
final-Levi quotient equivalence `finalLeviQuotientEquiv` carries
`μQ q` to `μR r`. The ambient orbit `O′` is `liftedOrbitClass` of `O`,
which applies the inverse final-Levi point map to representatives.
The field `orbit_match` is `liftedOrbitClass_match`, rewritten by
`finalLeviPointsEquiv_eq_leviEquiv`: every unitary representative of
`O` is equivalent to the pullback along `lift.leviEquiv leviEquiv` of a
unitary representative of `O′`, and the two orbit formal degrees agree.

## Haar measures

Every group and radical Haar measure in the match is
`subgroupCompactOpenHaar`, of mass one on the trace of `KM` for the
inner groups and on the trace of `K` for the lifted groups. The private
lemma `finalLeviHaar_measurePreserving` gives the field `levi_measure`.
By the trace hypothesis and `innerLeviPointsEquiv_coe`, the preimage
under the composite final-Levi map of the trace of `K` is the trace of
`KM`. The image of the inner measure is therefore a regular left Haar
measure of mass one on the trace of `K`, and
`compactOpenHaarAlong_eq_of_mass_one` identifies it with the lifted
measure.

The intermediate radical Haar measure and its modulus are
`intermediateRadicalHaar` and `intermediateModulus`. The field
`constantTermModel` is `sourceConstantTermModelComparison`, applied with
the trace hypothesis and the coercion identities
`innerLeviPointsEquiv_coe` and `innerRadicalPointsEquiv_coe`. The field
`transitivity` is `sourceRadicalTransitivity`, applied with the radical
product supplied by `atInheritedTorus`.

## The two evaluations

The inner evaluation is `fourierAnalyticAt` on `M`. It uses the
restriction of `ρ` along the inclusion of `M`, the maximality of the
inherited split torus of `M` from
`isMaximalSplitTorus_semistandardLeviSplitTorus`, the closed
embedding from `isClosedSubgroup_restrict_semistandardLevi`, the compact
data `dM q` and the measure `μQ q`. The lifted evaluation is
`fourierAnalyticAt` on `G` with `ρ`, `d r` and `μR r`. Both use the
square integrability of the orbit representatives from
`orbitRepresentative_isSquareIntegrable`. The heights are the matrix
heights of the two embeddings, and the weights `innerXi` and `liftedXi`
are the functions provided by the two applications.

## Radical integrability

Let `f` be an ambient Schwartz function. Its two-sided translate is
again an element of the Schwartz space (`Space.translate` for the
weights `rationalTranslationWeights`). The constant-term estimate of
the lifted evaluation, through `integrable_of_mem_schwartzSubmodule`,
gives integrability of the translate over the lifted radical at every
final-Levi point `lift.leviEquiv leviEquiv l`. This is the field
`radical_integrability`.

## Source

The construction follows the proof of Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d’après Harish-Chandra)*,
VIII.2.1, printed pp. 321–322, which applies VII.1.2 on both groups and
uses the commutative diagram of III.6, printed p. 272, with the compact
Haar normalization of I.1, printed p. 240.
