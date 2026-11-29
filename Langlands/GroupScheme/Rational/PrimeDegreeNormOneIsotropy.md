# Prime-degree inner type A and norm-one tori

`Langlands.GroupScheme.PrimeDegreeNormOneIsotropyStatement` applies to a
simply connected anisotropic inner group of type \(A_n\) over an infinite
field `F`. If \(n+1\) is prime and the group becomes isotropic over a Galois
extension `L/F` of degree \(n+1\), then the norm-one torus of `L/F` embeds
as a maximal torus and splits over `L`.

Anisotropy and the inner type give an actual norm-one presentation by a
central division algebra of reduced degree \(n+1\).
`CentralSimpleUnits.normOneBaseChangeIso` identifies scalar extension of
this group scheme with the norm-one group of the scalar-extended algebra.
It comes from associativity on tensor units and the compatibility of
reduced norms on all test algebras. A Wedderburn matrix presentation of
that algebra has matrix size at least two by the split-rank formula and
isotropy. Since the reduced degree is prime, the matrix size equals the
reduced degree and the division factor has dimension one. Thus `L` splits
the original division algebra.

The degree equality gives a field embedding into the division algebra.
The resulting norm-one torus is maximal by
`CentralSimpleUnits.centralSimpleMaximalSubfieldTorus`. Transporting the
inclusion through the original norm-one presentation gives the stated
actual torus in the given group.

For \(n=4\) this is the norm-one torus step in V. Platonov and A. Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 393–394.
