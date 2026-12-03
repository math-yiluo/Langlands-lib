# Regular Hecke induction with the auxiliary stabilizer over a joint closure

`Langlands.Global.exists_regularHeckeInduction_datum_at_with_jointClosure`
uses the joint-closure spaced realization
`HarrisDatumCharacterRealizationJointClosureSpacedStatement` in the
[distinguished-place induction](HenniartRegularHeckeInductionDatum.md).
The auxiliary character `χs` has exact Weil stabilizer over the Galois
closure of the compositum of the inducing local field `B` with the
supplied finite local field `Taux`. This fact is returned together with
the ordinary spaced datum, the unique inducing place, the cuspidal class
and the unramified correction for the prescribed Weil induction.

The proof applies `exists_regularHeckeInduction_datum_at_with_character_property`
with the joint-closure exact stabilizer as the property of the auxiliary
character. The character realization supplies both the spaced datum and
that property for the same character. The induction and its correction
use the distinguished place, so they carry the auxiliary condition
through to the conclusion.
