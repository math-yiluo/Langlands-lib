# Admissibility and multiplicities of irreducible unitary representations

`irreducibleUnitaryMultiplicity` proves `IrreducibleUnitaryMultiplicityStatement`. It applies to the full Cartan fixed subgroup of the linear real reductive group, with the hypotheses of that statement. It supplies the multiplicity constant `C = 1`.

The admissibility conjunct is `RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`. For the multiplicity conjunct, the regular matrix realization has a star-polar complex image, and its unitary preimage is the maximal compact subgroup. The compact-type multiplicity bound for this realization follows from `finrank_intertwiners_le_of_isStarPolar`.

The admissibility and linear multiplicity estimate are the conclusions of Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 8.1 (pp. 205–207), and Wallach, *Real Reductive Groups I* (1988), Theorem 3.4.10 (p. 85), in their respective settings. The star-polar realization supplies the finite-dimensional tests for the group hypotheses in the Lean statement.
