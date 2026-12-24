# The scalar equation for a mixed chain with component-tempered input

`MixedComponentScalarFamilyStatement` gives a conditional version of the last induction step in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–137. Fix the original marked summand `c` and a chain `C` satisfying case (4c) of Lemma 7.2.3. The conclusions are a lift `StarLiftC` for the mixed branch of the packet induction and the original equality `c.X.D.Equation` of §6.5. The universe parameters `n`, `f` and `j₁` of `StarLiftC` specialize to `max u ul`, `max o t` and `o`.

The statement uses the component results listed in `MixedLift.Lemmas` and `StarCaseCLemmas`, the packet and component-tempered inputs at the original group, `MixedPlane.BinaryTempered` and `MixedPlane.BinaryBound`, `StandardRange` and `BlockTraceCatalog`. `MixedComponentScalar.FamilyModels` specifies the remaining comparisons in the ordinary presentation case.

* `Coordinates` identifies the Weil factors and their block traces in the changed rank, with the basis used for the Jacquet calculation. The replacement uses the identity on the labels that occur. Their conjugate self-duality is accounted for in the block names and original packet data.
* For the two exchanged presentations and any realized counts, the hypotheses include the existence inputs for the marked induction, normalization and an inner presentation of degree at most the new ambient degree. This restricts the assertion to the case in which that presentation is available. The split orthogonal plane with a forbidden one-dimensional Levi beside split rank zero needs a separate argument.
* For the realized inner counts, `FamilyRow` compares the two standard module families by the Aubert and diagonal comparisons, the Jacquet selection data on the fixed family of occurrences and vanishing at missing lengths. Both diagonal **parameters** must be tempered. The mixed parameter may be non-tempered.
* `MixedComponentLift.FamilyOrders` and `MixedComponentLift.FamilyRealizations` supply the ordered products, geometric models of the refined diagram, and the comparisons in good type, including the Jacquet table for the last factor. Their arguments use exactly this row and these counts.

In particular the smaller scalar and the scalar of the original summand are conclusions of the argument. This conditional statement does not construct all the comparison models from the packet hypotheses.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
