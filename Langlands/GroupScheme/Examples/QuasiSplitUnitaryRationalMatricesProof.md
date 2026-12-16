# The rational matrix comparison for the hyperbolic unitary plane

`Langlands.GroupScheme.QuasiSplitUnitary.rationalMatrices` proves
[`RationalMatricesStatement`](QuasiSplitUnitaryRationalMatricesStatement.md).
Write \(A=M_2(E)\) and \(M=\texttt{rationalMatrixCoordinates b c}\). All formulas
below apply to this homomorphism. The individual lemmas allow any automorphism
of the quadratic extension, since the calculation uses only the involution and
the unitary point construction. The theorem assembles them in the nonidentity
case. Only the embedding and the assembled theorem require a local field.

## Image and inverse

`rationalUnitaryEquiv b c` identifies the rational points with the subgroup of
units of \(A\) satisfying \(m m^*=1\). Forgetting the unit and subgroup data is
injective, which gives `rationalMatrixCoordinates_injective`. The subgroup
condition gives `rationalMatrixCoordinates_mul_adjoint`. Conversely, a square
matrix over a field with a right inverse has the same left inverse. Thus if
\(m m^*=1\), the two matrices make a unit. Applying the inverse equivalence to
this unit in the subgroup gives a rational point with matrix \(m\). This proves
`mem_range_rationalMatrixCoordinates`. The equivalence preserves inversion and
the inverse of a unit equals any right inverse, giving
`rationalMatrixCoordinates_inv`.

## Topology

`isEmbedding_rationalMatrixCoordinates` uses the following composition.

1. `GaloisPointComparison.rationalCoeffEquiv_eq` identifies the change from
   sections to affine points over \(F\) with the map underlying
   `rationalPointsAffineHomeomorph`. This starts with exactly
   `rationalPointTopology` on sections.
2. `SchemeModel.unitaryAffinePointsContinuousEquiv` identifies those affine
   points homeomorphically with the unitary subgroup of \((F\otimes_F A)^\times\),
   using the module topology on the tensor product.
3. For a continuous algebra involution \(\sigma\), sending a unitary element to
   its value is an embedding. Indeed the units topology records both value and
   inverse via `Units.embedProduct`. On the subgroup this pair is
   \((x,\sigma(x))\), with the second component in the opposite ring. It can
   therefore be recovered continuously from the value. `IsEmbedding.of_comp`
   applies to the value map followed by this graph map.
4. On \(F\otimes_F A\) the extended involution is continuous by linearity.
   The tensor identification \(F\otimes_F A\simeq A\) and its inverse are
   continuous for the same reason with module topologies. The normed field
   structure `LocalGalois.localNormedField F` has the given base topology and
   is complete. The spectral norm gives a normed \(F\)-algebra structure on
   \(E\), so the entrywise topology on \(A\) is Hausdorff with continuous scalar
   action. By `isModuleTopologyOfFiniteDimensional` it is the \(F\)-module
   topology.

## Entry comparison

`rationalMatrixCoordinates_apply` shows that an entry of \(M(g)\) is obtained
by applying `WeilGm.sectionTensorEquiv` to the corresponding entry of
`matrixCoordinates b c` at the identity test. This is the direct link to
`pointsEquiv`. The argument uses `SchemeModel.unitaryPointsEquiv_naturality`
along `ringTestSelfIso` and reduces the two coefficient comparisons to pure
tensors by additivity. For \(r\otimes m\), both give
\(\Gamma\mathrm{SpecIso}(r)\,m_{ij}\). Indeed the underlying test morphism is
the identity and `Corepresented.affineSectionsIso_hom_ringHom` identifies the
affine comparison on sections with that same evaluation.

The ring equivalence preserves and reflects zero and one. Applying it to
`mem_diagonal`, `mem_upperUnipotent` and `mem_lowerUnipotent` gives the three
lemmas with suffix `_iff_rationalMatrixCoordinates`, with the same order of
entry equations as the original lemmas.

Finally `rationalMatrixCoordinates_cocharacter` specializes
`pointsEquiv_weightCocharacter` and `diagonalUnitary_val`. On the right tensor
factor the scalar \(r\) gives \(1\otimes r\), which evaluates to the image in
\(E\) of \(\Gamma\mathrm{SpecIso}(r)\). The weights \(1,-1\) therefore give the
value of `Gm.affinePointsEquiv` mapped to \(E\) and its reciprocal. Both
off-diagonal entries vanish.
