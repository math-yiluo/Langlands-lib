# Assembling the comparison from the local expansions

`sliceAssembly` proves `SliceAssemblyStatement`. Use the subsingleton height
space from `AssemblyInputs`. Fix a linear parameter. Its radius is nonnegative
by `HeckeParameter.t_nonneg`, so both expansions, the class identity and the
ordinary comparison at every level apply there. Extract the local models,
completions, Haar factors and slices for this parameter. By the transfer
hypothesis in `AssemblyTheorems`, the elliptic or proper data on each slice
give `SliceIdentity` with the completed operators.

Apply the matching result on these slices with the specified local
realizations and unramified pairings. The spectral frame provides its
counted spectrum. This proves `Matches` for each original occurrence model.

For global detection take the symmetric approximating kernels indexed by
`LevelTest`, using the smooth structure at infinity, the ordinary stage and
the hypotheses on levels and involutions. Forget the level constraint on
each test while retaining its index and underlying function. This preserves
the approximation property. Apply the global assembly result to these
kernels, the frame and its spectrum, injectivity and exhaustion, using the
same class and level expansions and the just proved matching on each fibre.
