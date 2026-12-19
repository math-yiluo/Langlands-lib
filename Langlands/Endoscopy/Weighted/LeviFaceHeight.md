# Actual heights on the Levi subgroups of the faces of the connected centralizer

`leviFaceHeight : LeviFaceHeightStatement.{u, v, w, w'}` proves the statement
`LeviFaceHeightStatement` of `Langlands.Endoscopy.Weighted.CentralizerFace`
(Waldspurger, *L'endoscopie tordue n'est pas si tordue: intégrales orbitales*,
§4.4, pp. 146–147): given the data on the connected centralizer `D` (the model
`K_η`, the Levi `R`, a root realization with the torus `A_R`, and height data on
`D` built on them), for every face `Q` with its Levi subgroup `L_Q` and the
subgroup `K_η ∩ L_Q(F)` there are height data on `L_Q` for the face `Q` that are
actual in the sense of `LeviFaceHeightData.IsActual`.

## Proof

The theorem applies `leviFaceHeight_of`
(`Langlands.Endoscopy.Weighted.LeviFaceHeightProof`), which derives
`LeviFaceHeightStatement` from two statements about tori, to their proofs:

- `IntegralModel.torusModelCocharacter`
  (`Langlands.GroupScheme.IntegralModel.TorusCocharacterProof`) proves
  `IntegralModel.TorusModelCocharacterStatement`: every `F`-cocharacter of the
  generic fibre of a torus over `𝒪_F` extends to a cocharacter over `𝒪_F`;
- `splitTorusRootNegation`
  (`Langlands.GroupScheme.Rational.SplitTorusRootNegationProof`) proves
  `SplitTorusRootNegationStatement`: the relative roots of a homomorphism from
  a split torus to a connected reductive group are closed under negation.

The construction of the height data on `L_Q` (its reductive model as the
integral dynamic centralizer of an integral cocharacter of `A_R`, the subgroups
`N S` as preimages of the unipotent radicals of the chambers `Q ∪ S` of `D`,
the Iwasawa factorization on `L_Q`, and the verification of the clauses of
`IsActual`) is described in `LeviFaceHeightProof.md`.
