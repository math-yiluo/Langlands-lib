# The degree and label of the specified extension

In the notation of `RationalRealization.Matches`, take an `ExtensionSystem`
`I` for `extensionData C Z e`, where `e` identifies its index set with the
roots of the rational chart. The following comparison is internal to the
Library and relates the terminal construction to the two character formulas
in AGIKMS, Appendix B, §§B.4–B.5.

* `labelNontrivial` uses faithfulness of the rational Aubert action. On a
  nonzero representation the identity and zero maps are distinct, so their
  images must also be distinct. The irreducible model is nonzero, and
  comparison at its rank transports nontriviality to the connected terminal
  quotient.
* `extensionDegree` compares the two upper bounds for nonzero terms of the
  complex. If the extension degree is larger, `labelExact` forces every
  summand of its last term to vanish, contradicting nontriviality of the
  extension terminal. If the rank is larger, vanishing for `I` kills every
  summand there, contradicting `labelNontrivial` by surjectivity of the
  terminal projection. The reindexing preserves cardinalities in both
  arguments.
* `extensionTerms` applies `extension_label` with this equality and the
  rational exactness result. `extensionLabel` then identifies the assembled
  dual of the model of $\pi$ with the twist of `I.models.sharp π` by the
  center correction `Z.correction D`.

In `AssembledComparison.centerImages` take the dual models to be `I.models`,
the measure to be `L.identityHaar` and the individual terms at `a i` to be
`J.matchesFamily.extensionTerms Z e I (a i)`. This supplies the character
comparison for each irreducible summand even when their degrees differ.
