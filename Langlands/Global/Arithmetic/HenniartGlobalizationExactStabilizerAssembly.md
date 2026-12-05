# Henniart's relative globalization from the exact-stabilizer Proposition 4.8

`Langlands.Global.henniartGlobalizationExactStabilizer` proves
`Langlands.Global.HenniartGlobalizationExactStabilizerStatement` at all four of
its universe parameters `uK`, `uQ`, `uW` and `uP`, with no hypotheses. The
statement is the implication from Harris (1998), Proposition 4.8 in its
exact-stabilizer form `Harris.Proposition48ExactStabilizerStatement` to the
relative form `RelativeGaloisGlobalization` of Henniart (2000), Théorème 3.1
(Sections 3.3–3.7).

## Proof

The proof is a single application of
`Langlands.Global.henniartGlobalizationExactStabilizerReduction` (module
`Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerProof`). That
theorem proves `HenniartGlobalizationExactStabilizerReductionStatement`, whose
five hypotheses are local statements and whose conclusion is the target
statement. The proof supplies the five hypotheses, in order, by these Library
theorems, none of which takes hypotheses:

1. `Langlands.LocalClassField.commonClosureReciprocityExistence` (module
   `Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof`) proves
   `LocalClassField.CommonClosureReciprocityExistence`: normalized local
   reciprocity families exist.
2. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localInducedRestriction`
   (module `Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof`)
   proves `LocalInducedRestrictionStatement`: Tate's local restriction formula
   for induced reciprocity representations.
3. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedCentralCharacter`
   (module `Langlands.Automorphic.AssociatedCentralCharacterProof`) proves
   `AssociatedCentralCharacterStatement`: the central character comparison.
4. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction`
   (module `Langlands.Automorphic.AssociatedSupercuspidalInductionProof`) proves
   `AssociatedSupercuspidalInductionStatement`: the associated supercuspidal
   induction (Henniart 2000, Théorème 2.4).
5. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localTransferReciprocity`
   (module `Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof`)
   proves `LocalTransferReciprocityStatement`: local transfer reciprocity.

The universe parameters of these five theorems are determined by
unification with the hypotheses of the reduction statement at
`uK`, `uQ`, `uW`, `uP`: the first at `uK`, the second at `uW` and `0`, the third
at `0`, `uW`, `uP`, the fourth at `0`, `uW`, `uP`, `uP`, and the fifth at `0`.

## Consequence

With `henniartGlobalizationStatement_of_exactStabilizer` (module
`Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerStatement`),
the theorem gives `HenniartGlobalizationStatement`, the same conclusion from
`Harris.Proposition48Statement`.
