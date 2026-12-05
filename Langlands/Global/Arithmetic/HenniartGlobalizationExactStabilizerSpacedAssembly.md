# Relative globalization from the spaced exact-stabilizer proposition

`Langlands.Global.henniartGlobalizationExactStabilizerSpaced` proves the
Library proposition
`Langlands.Global.HenniartGlobalizationExactStabilizerSpacedStatement.{uK, uQ, uW, uP}`
of the module
`Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerSpacedStatement`,
with no hypotheses and with its four universe parameters left independent.

The proposition is itself an implication. Its premise is
`Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}`, Harris's
Proposition 4.8 over CM bases whose maximal totally real subfield has even
degree, with the exact Weil stabilizer at the auxiliary place and archimedean
weights at distance at least two. Its conclusion is
`RelativeGaloisGlobalization.{uK, uQ, uW, uP}`. This theorem proves the
implication; it does not prove Proposition 4.8.

## Implemented proof

The proof is one application of
`Langlands.Global.henniartGlobalizationExactStabilizerSpacedReduction`
(module `Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerSpacedProof`).
That theorem proves
`HenniartGlobalizationExactStabilizerSpacedReductionStatement`, whose five
premises are local statements and whose conclusion is the target
proposition. Each premise is supplied by a Library theorem that proves it
without hypotheses:

| Premise of the reduction | Library theorem | Module |
| --- | --- | --- |
| `LocalClassField.CommonClosureReciprocityExistence.{uK}` (a geometrically normalized coherent local reciprocity system on the finite extensions of each p-adic field) | `Langlands.LocalClassField.commonClosureReciprocityExistence` | `Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof` |
| `LocalInducedRestrictionStatement.{uW, 0}` (local restriction of induced relative Weil representations) | `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localInducedRestriction` | `Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof` |
| `AssociatedCentralCharacterStatement.{0, uW, uP}` (central character of an associated cuspidal representation) | `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedCentralCharacter` | `Langlands.Automorphic.AssociatedCentralCharacterProof` |
| `AssociatedSupercuspidalInductionStatement.{0, uW, uP, uP}` (local components as inductions of supercuspidals) | `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction` | `Langlands.Automorphic.AssociatedSupercuspidalInductionProof` |
| `LocalTransferReciprocityStatement.{0}` (transfer of a local Weil map is inverse local reciprocity) | `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localTransferReciprocity` | `Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof` |

The Lean term passes these five theorems, in this order, to the reduction.
No universe annotation is written in the term: elaboration against the
stated type `HenniartGlobalizationExactStabilizerSpacedStatement.{uK, uQ, uW, uP}`
fixes the reduction at `{uK, uQ, uW, uP}` and each input theorem at the levels
shown in the table, which are the levels the reduction requires. Each input
theorem is universe polymorphic, so all of these instances exist.

## Mathematical content

The mathematics is in the reduction and its inputs. The reduction implements
the common-base and Brauer-induction argument of Henniart (2000), Théorème 3.1
and §§3.3–3.7, over one CM base of even real degree (the quadratic subfield
of Henniart (2001), §5.1). There, Harris's Proposition 4.8, with the
stabilizer condition of Harris (1998), §4, equation (4.12), produces for each
monomial Brauer generator a cuspidal weak induction of a regular
conjugate-inverse Hecke character; after an unramified twist of modulus one,
its local class at the distinguished place is that generator. The five local theorems above remove
the remaining hypotheses of the reduction, so Proposition 4.8 in its spaced
exact-stabilizer form is the only premise left.
