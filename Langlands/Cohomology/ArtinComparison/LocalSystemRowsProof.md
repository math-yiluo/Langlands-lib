# Classical cohomology rows of elementary fibrations

`artinElementaryFibrationLocalSystemRows` proves
`ArtinElementaryFibrationLocalSystemRowsStatement` from [LocalSystemRows](LocalSystemRows.md).
For an elementary fibration over a smooth affine complex base, take the constant
sheaf associated to a module with finite underlying set. Its ordinary higher direct
images along the map on complex points vanish in degrees at least two. The homology
sheaves of the direct image of its injective resolution are finite locally constant
in degrees zero and one.

The proof applies `artinElementaryFibrationLocalSystemRowsReduction` from
[LocalSystemRowsReduction](LocalSystemRowsReduction.md) to two theorems.

- `elementaryFibrationLocalTriviality` gives local product presentations on complex
  points over open neighbourhoods in the base.
  [ElementaryFibrationLocalTriviality](ElementaryFibrationLocalTriviality.md)
- `puncturedCurveCohomology` gives vanishing in degrees at least two and finiteness
  in degrees zero and one for the constant-coefficient cohomology of the complex
  points of the punctured curve.
  [PuncturedCurveCohomologyProof](PuncturedCurveCohomologyProof.md)

The reduction uses the local triviality description of SGA 4, Tome 3, Exposé XI,
Variante 4.6 (printed p. 77). It computes the direct-image homology sheaves on
trivializing opens from fibre cohomology using a basis of contractible opens.
The identification with the right derived functors of direct image gives the
vanishing assertion in the target statement.
