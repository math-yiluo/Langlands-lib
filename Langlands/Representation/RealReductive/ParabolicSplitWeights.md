# Simultaneous split eigenspaces of a parabolic module

For a module $W$ of the real parabolic pair, `splitWeightSpace W μ` is the
intersection of the eigenspaces for all real split vectors $H$, with
eigenvalues $\mu(H)$. The parameter is a real-linear complex-valued form.
`SplitWeight W` indexes those forms whose simultaneous eigenspace is nonzero.

`splitWeightModule` equips this eigenspace with a zero Levi module structure.
The compact action preserves the eigenspace by `realParabolicAdjoint_split`
and compatibility of the two actions. For the infinitesimal action,
`bracket_zeroLevi` and complex linearity show that the zero Levi commutes
with the split component. Restriction to the zero Levi respects the tangent
condition by the definition of `realParabolicPair`, and restriction to the
stable subspace uses `isGKModule_restrict`.

`splitWeightDecomposition` assumes that $W$ is finite dimensional and its
simultaneous eigenspaces span. It constructs the splitting required by
`SplitWeightDecomposition.filtration`. The eigenspaces are independent by
`iSupIndep.iInf` applied to the individual split operators, followed by
restriction to linear forms. Finite dimensionality thus makes `SplitWeight W`
finite. Independence and spanning give an internal direct sum. The projection
onto any one coordinate commutes with every operator preserving all summands,
as can be checked on each summand and extended by addition. This gives both
types of zero Levi equivariance and recovers the split eigenvalue on the
projected vector. The projection identities also prove that summing all
coordinates recovers the original vector.
