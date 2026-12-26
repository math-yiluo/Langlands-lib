# Proof of the late steps on a local Weil group

`Langlands.Endoscopy.Classification.padicLate` proves [`PadicLateStatement`](PadicLate.md).

For a tempered parameter use `of_padicTests`. Away from an abelian identity subgroup of index two the input supplies the full-center test. In the exceptional case compactness gives a character quotient of modulus one by `binaryCharacters`. In the split alternative transport the index equality and apply `binaryTransfer` to ECR1 and the torus tests. This gives the character quotient for each occurrence even when labels repeat. `of_temperedTests` gives component temperedness and positive invariant forms. Applying this argument to ECR1 in the tempered relations and adjoining the given multiplicity freeness proves the tempered stage.

In `of_towerStrings` take the Weil factor and Deligne length from `TensorCatalog.weilRow`. Apply `blockStrings` to that family, the determinant identity, and the identification `FromRows` for the actual general linear assignment. This gives `ProperSpeh` simultaneously for all keys in this tower.

For the first late implication `lateInput_of_earlier` uses the all-parameter relations to pass from the earlier comparison to the extracted one. For the second implication fix a parameter.

* In the tempered case use ECR1 from the all-parameter relations and the preceding character argument.
* In the non-tempered distinct good case the degree is positive. Apply `unitary_members` to the extracted fibre with its discrete realization.
* Otherwise obtain the smaller packet relations from `Below`. Combine them with the current all-parameter relations and the residual data by `normalizedInductionOfSmaller`. Apply `lateSpeh` with the general linear result above. `component_unitary_of_induction` uses the smaller positive forms, normalized induction and the inclusions of the irreducible summands. It transports the result along the occurrence matching.

Take $N$ equal to the degree of each index and compose the implications. Specialize at `oddSO 2` and apply the two exclusion theorems for `mixedPlane`.
