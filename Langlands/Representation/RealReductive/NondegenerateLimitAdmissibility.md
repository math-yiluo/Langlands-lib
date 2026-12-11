# Admissibility and scalar commutant of nondegenerate limits

The tensoring construction in `IsLimitOfDiscreteSeries` embeds the Harish-Chandra module of the limit in the tensor product of the discrete-series module and a finite-dimensional module. The discrete series is unitary when the group is connected and has a compact Cartan. Its admissibility passes to the tensor product and to the embedded module, and `isAdmissibleLC_of_admissible_harishChandra` gives admissibility of the Hilbert action.

`identityComponentMaximalCompact` is the image in the ambient group of the maximal compact subgroup of the identity component. A nondegenerate limit restricts to a finite internal sum of connected limits. For each matrix type of that compact subgroup, the coordinate projections give an injection of the ambient intertwiner space into the product of intertwiner spaces of the summands. This gives admissibility for that subgroup.

The Harish-Chandra space of the restriction to the identity component is dense and supplies a nonzero vector finite for the compact subgroup. Admissibility and irreducibility then give a scalar continuous commutant by `hasScalarCommutantLC_of_admissible`.
