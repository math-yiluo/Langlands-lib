# The sign of a split torsion factor

`kpSplitTorsionStarSign` proves `KPSplitTorsionStarSign` in positive rank. Suppose $g=su$ is a topological Jordan decomposition, the characteristic polynomial of $s$ splits, $s^n$ is scalar, and $g^n$ is regular semisimple. For even $n$ prime to the residue characteristic with $2$ a unit, the star sign of $g$ is one. This proves the split case of the sign rule defining `kpFactorSign`.

The proof uses the split eigenspaces of $s$ as in `KPSplitTorsionLevi`. Ordinary conjugacy suffices, so no integral coordinates are assumed. In these coordinates $s$ is block scalar and $u$ lies in the same Levi. The diagonal scalars are roots of unity and hence units. Some positive power of the conjugate of $u$ lies in the standard maximal compact by convergence. Its Levi blocks are integral invertible matrices, so each original block determinant is a unit by `kpLeviDeterminants_unit`.

The scalar power hypothesis gives regular semisimplicity of $u^n$. By `kpStarSign_levi_of_unit` the products of block signs give the signs of both $g$ and $u$, since all the pairwise determinant symbols in `kpStarSign_leviEmbedding` are trivial. The scalar law `kpStarSignScalarLaw_of_regular_pow` preserves each block sign by the same unit calculation. Finally `kpStarSign_eq_one_of_tendsto_coprime` gives the sign of $u$.
