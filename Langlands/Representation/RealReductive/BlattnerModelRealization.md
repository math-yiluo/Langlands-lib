# Realization of discrete-series parameters from Blattner models

`HasBlattnerModels` asks for an algebraic `IsBlattnerModel` for every
regular Harish-Chandra parameter on one compact Cartan. This separates
the construction and descent in A1–A3 of
[WP7A](../../../notes/representation/real-reductive-groups-design.md)
from the passage to Hilbert representations. The proof of
`hasBlattnerModels_of_integralCover` chooses the cover of A2, pulls back
the parameter, uses A1 with the resulting integral half sum, and descends
the model by A3.

The proof applies `exists_blattnerModel_of_integralCover` from
`FullSliceBlattnerRealization` at each parameter. That module also
supplies the two transport lemmas used below.

## Passage to the discrete series

For a connected group, `IsBlattnerModel.exists_discreteSeriesOfParameter_of_regularCharacter`
uses the invariant positive form and `UnitaryCompletion.exists_isUnitaryGlobalization`
to realize the algebraic model as the Harish-Chandra module of a unitary
Hilbert representation. `IsUnitaryGlobalization.isIrreducible` gives
topological irreducibility. The Lie intertwining relation transfers the
strictness by `GKModule.HasStrictCoinvariants.of_surjective` and
the multiplicity formula by `HasBlattnerSpectrum.of_equiv`.

The compact Cartan forces the norm-one group to be the whole group.
Strictness now gives square integrability by A4. Unitary admissibility
and `irreducibleAdmissibleCharacters` give a central character, and the
split component acts trivially. Apply the regular character hypothesis
S13.1 with these characters, then A6 to the transferred Blattner spectrum
and the resulting regular trace. This supplies the character formula in
`IsDiscreteSeriesOfParameter`.

`HasBlattnerModels.realize` performs this construction for each regular
parameter at the prescribed Haar measure. Its conclusion is the
hypothesis `HasDiscreteSeriesParameterRealization` used in
`DiscreteSeriesCartanMomentRecognition`. Only S13.1 on this group with
the specified Borel structure is needed for regularity.
