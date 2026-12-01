# Level-zero labels for maximal simple types

`exists_maximalLevelZeroLabelMap` proves the level-zero clause of `GLMaximalSimpleTypeLabelBoundStatement`, using the degenerate labels of BK94 (3.8) on printed p. 126. A maximal level-zero type is exhibited on a lattice chain of period one. Lifting its given layer basis yields a basis of the zeroth lattice and a fraction-field basis, so the layer rank equals the ambient rank. The basis change conjugates the lattice unit group to the standard integral matrix subgroup. `layerReduction_eq_matrix_reduction` identifies the layer quotient with entrywise residue reduction in these coordinates. `tensorPowerOneEquiv` identifies the one-fold tensor action with the cuspidal action.

The proof chooses a finite cuspidal class for each type in these common coordinates and applies the finite cuspidal label embedding over the residue field. Equal polynomial labels give equivalent finite cuspidal representations. Pulling back their equivalence along standard reduction gives isomorphic pairs on the integral subgroup. Composing with the basis-change conjugacies and using the matrix-to-linear isomorphism shows that the original pairs are conjugate.

The retained source and page references are recorded with `GLMaximalSimpleTypeLabelBoundStatement`.
