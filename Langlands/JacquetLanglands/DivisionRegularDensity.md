# Open units and dense regular elements in a division algebra

The module `Langlands.JacquetLanglands.DivisionRegularDensity` proves three
topological facts. Let `F` be a nonarchimedean local field and `D` a
finite-dimensional division algebra over `F` with its `F`-module topology.

- `localField_nhdsNE_neBot`, `localField_infinite_of_mem_nhds`: no point of `F`
  is isolated, because `F` is not discrete
  (`BruhatTits.localField_not_discreteTopology`); hence every neighbourhood of a
  point of `F` is infinite.
- `isOpenEmbedding_units_val`: `Units.val : Dˣ → D` is an open embedding. With
  inversion continuous on the nonzero elements of `D`
  (`continuousInv₀_division`, module
  `Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof`),
  `Units.isEmbedding_val₀` makes it an embedding; its range is the open set of
  nonzero elements.
- `exists_isRegular_mem` (characteristic zero, `D` central over `F`): every
  open subset `U` of `Dˣ` containing a point `u₀` contains a regular unit
  (`IsRegular F D`: separable reduced characteristic polynomial). The image of
  `U` in `D` is open; read in the coordinates of a basis of `D` over `F`, it
  contains a product of open subsets of `F` around the coordinates of `u₀`, each
  infinite by the first item. The Library's
  `Langlands.CentralSimple.exists_separable_reducedCharpoly_in_basis_box` gives
  a point of this product with separable reduced characteristic polynomial; it
  lies in `U`.

The last item is the density of the regular set in the units of a central
simple algebra over an infinite field: the regular set is the complement of the
zero set of a nonzero polynomial in the coordinates (the discriminant of the
reduced characteristic polynomial), and such a polynomial cannot vanish on a
product of infinite sets.
