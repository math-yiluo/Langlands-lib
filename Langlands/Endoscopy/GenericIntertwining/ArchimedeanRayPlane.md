# Complex coordinates on fixed root planes

`SmoothModel.RootBases.ComplexPlane B V f` is a condition on a map from
$\mathbb C$ to the group and a real subspace $V$ of the ambient algebra.
Each value of $f$ lies in `R.expSet V`. There is an orthonormal real basis
of $\mathbb C$ indexed by `Fin 2` on which $f$ is injective and whose image
is the set of exponentials of the vectors of `B` in $V$. This formulation
of the basis comparison for `Wall.ComplexCoordinate` imposes no linearity
on $f$ and uses no ordering of the selected vectors.

`ComplexPlane.radical` gives membership in the target nilradical subgroup
when $V$ is the reverse space of a lift. `ComplexPlane.coordinate` uses
`rayBasisExp_inversion` for a lift to that same target with representative
one. Its initial bases may be different from `B` provided their vectors
have the same range. Conjugation is then trivial, and the range of the
exponentiated inversion basis is the set in the plane condition. The
reverse exponential homeomorphism and basis injectivity make this second
parametrization injective too. Matching the two ranges reindexes the
orthonormal basis to give `ComplexCoordinate`.

The accompanying geometric lemmas explain how to use this comparison at
a chamber crossing. For a lift with representative one, `split_le_of_one`
gives inclusion of split parts and `raySpace_of_one` identifies the two
spaces of a root direction by transport of root spaces. `crossing_spaces`
applies the ray identities for the ratio of chamber labels to identify
the forward and inverse reverse spaces with the negative and positive ray
spaces, respectively, when the positive sets differ by the given crossing.
