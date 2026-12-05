# VI.3.1 component continuity at the source compact

Waldspurger (2003), registered as `waldspurger-2003-plancherel`, Proposition VI.3.1
(printed pp. 302–305; PDF page = printed page − 234), states that the wave packet of a
component is a continuous linear map from `C^∞(O,P)` to the Schwartz space. In VI.1
(printed p. 295) Waldspurger fixes a semistandard parabolic subgroup `P = MU`, one containing
the fixed maximal split torus `A_0`, and a unitary discrete-series orbit `O`. Proposition
VI.3.1 (p. 302) is stated for that `P` and `O`. On p. 303 the proof chooses a standard
parabolic subgroup `P′`, containing the fixed minimal parabolic `P_0`, for the constant-term
argument on a face of the dominant cone (I.1, pp. 238–239, separates the semistandard and
standard parabolic subgroups). The module proves
`RationalSourceComponentContinuityStatement` as the theorem
`Langlands.HarishChandraSchwartz.rationalSourceComponentContinuity`. It reduces the
semistandard form `GlobalSynthesis.ComponentContinuityStatement` to the standard-Levi form
`StandardLeviPlancherelWavePacketAtRankStatement`: the reduction lemmas below take that
statement at one rank as a hypothesis `hstd`, and the final theorem supplies it by
`standardLeviPlancherelWavePacketAtRank` (module `StandardLeviPacketProperFaceExpansionProof`),
which proves it at every rank. The model independence of the source packets enters
through the theorem `SourceModelComparison.modelSourceComparison`
(`RationalSemistandardSourceModelComparisonProof`). The reduction
is derived content and is the route of the Lean proof, not the source's. The theorems
start from an arbitrary semistandard index. They re-choose the generic cocharacter, and with
it the minimal parabolic and the chamber, so that the given inducing parabolic becomes
standard. They then change the Levi model and the Schwartz weight to the standard ones,
where the standard-Levi statement applies.

## The standard case: `exists_standard_continuous`

For the standard index `standardIndex hG hi hxi I` of a generic `xi`, its model
`standardLeviModel hG hi hxi I`, the compact picture `standardCompactData hG hi hxi I hK hPK`
and packet data `q` for the standard presentation
`StandardSourceComparison.presentation hG hi hxi I hzeta`, the theorem gives a continuous
linear `synth : ModelSectionSpace → RationalSchwartzSpace hK hPK rho` whose values are the
actual source packet `q.packetLinear`. The proof applies `hstd` at the relative rank of
`i` to the fields of `q`, with irreducibility and unitary regularity supplied by
`StandardSourceComparison.standard_irreducible` and
`StandardSourceComparison.standard_inverseRegular`, and takes its continuity component.
The section spaces agree definitionally. The value of the standard-Levi packet is the
source packet by `StandardPacketComparison.packet_eq_standard`, after unfolding
`StandardPacketComparison.standardPacket`, `rationalInducedOrbitWavePacket` and
`inducedOrbitWavePacket`.

## Change of model: `exists_model_continuous`

For an arbitrary Levi model `m` of a standard index, a split component `a` of `m`, a
quotient Haar measure `mu` invariant under inversion and square-integrable `pi`, the
theorem gives the same conclusion for the packet of `m, a, mu` at the standard compact
picture, provided the compact of `q` is `K` and `K` has the special-compact properties
for a generic `nu`. Let `b = a ≫ (m.schemeIso n).hom` for the standard model `n`. It is a
split component (`IsSplitComponent.comp_iso`), its valuation image has finite index
(`finiteIndex_splitValuationImage_of_isSplitComponent`), and the two split centers agree
(`splitCenterChoiceIndependence`). The standard case applies to `b`, the measure
`SourceModelComparison.quotientModelHaar` and `SourceModelComparison.squareIntegrable_modelHaar`.
It is composed with the continuous model change `ModelSectionTopology.sectionChangeCLM`
(`RationalSemistandardModelSectionTopology`), at the smoothness witness
`modelSmoothComparison`. The packet conclusion of
`SourceModelComparison.modelSourceComparison` identifies the resulting values with the packet of `m, a, mu`.

## Change of chamber: `exists_continuous_of_presentation`

For an arbitrary semistandard index `p` with a cocharacter presentation `r`, a Levi model,
a compact picture `d` with compact `K` and packet data with compact `K`, the theorem gives
a continuous linear map from `ModelSectionSpace m d pi` to `RationalSchwartzSpace hK hPK rho`,
where `hPK` is the Iwasawa decomposition for the generic chamber of `nu`. By
`exists_standardIndex_eq` (`RationalSemistandardStandardRechoice`), `p` is the standard
index of a generic `xi` for which the presenting cocharacter is standard; then the
presentation is definitionally the standard one. The Iwasawa decomposition holds for the
chamber of `xi` (`IsIwasawaPair.rationalChangeMinimal`), and `d` equals the standard
compact picture since `CompactData` is determined by its compact. The model change gives a
map into the Schwartz space for `xi`. The two Schwartz spaces have the same weight by
`rationalXi_changeMinimal`, and `exists_spaceCongr` turns that equality into a continuous
linear identity map between them.

## Assembly

`componentContinuity_of` proves `GlobalSynthesis.ComponentContinuityStatement` for all
families of split components, quotient Haar measures invariant under inversion, compact
pictures, presentations and packet data: at a component `theta`, it applies
`exists_continuous_of_presentation` to the chosen Levi model of `theta.1`, the orbit
representative and its square integrability
(`orbitRepresentative_isSquareIntegrable`). `ComponentTopologicalSpace` and
`componentToSmooth` are definitionally `ModelSectionSpace` and its `toSections`.
`rationalSourceComponentContinuity` proves `RationalSourceComponentContinuityStatement`,
whose premises include inverse invariance of the measures, the compact equalities and the
special-vertex compact; the special-compact properties are a premise of
`ComponentContinuityStatement` itself. It introduces these data and applies
`componentContinuity_of` with `hstd` given by `standardLeviPlancherelWavePacketAtRank` at
the relative root rank of the index.
