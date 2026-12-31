# From completed transporters to a local rational orbit chart

Fix a local Lie family $U$ at a regular parameter $x$. For an extension $K/F$,
`CompletedTransport` records orbit data for the scalar extension to $K$.
It specifies a rational base point in the ambient Lie algebra, an embedding
of a commutative group as the full stabilizer of its extension, and a
transporter to each extended class point of $U$. It requires that the class
points exhaust the rational points in that orbit up to rational conjugacy,
and that rational conjugacy of two class points forces equality of the
classes. Existence of these data is a separate orbit problem.

Take $K$ to be the completed maximal unramified extension and fix a lift of
geometric residue Frobenius. The group model of the local Levi gives the
smoothness and connected special fibre needed for `LangSubgroup.completed`.
`CompletedTransport.chart` combines the specified data with the following
consequences of scalar extension.

* `CompletedLieDescent` gives the fixed group and Lie loci, injectivity on
  Lie vectors, and equivariance of extension. The conjugation formula from
  `ScalarGalois` intertwines Frobenius with the group action.
* `CompletedIntegralLie` identifies the fixed integral level with the image
  of the original integral points and pulls the extended lattice back to
  the original lattice. Integral points preserve the extended lattice by
  the adjoint invariance of `RationalLie.lattice`.

For the topology, `extension_embedding` passes to affine coefficient points.
The ground field inclusion induces an embedding on those points if the
ground field has the induced topology. The coefficient comparisons on both
sides are homeomorphisms, so rational extension is a topological embedding.
For the completed field the norm formula gives an isometric inclusion,
proving `field_inducing`. This yields `embedding` for the chart, while
`descends` gives descent of all fixed group elements. Together they supply
the group hypotheses for the compact subgroup comparison in `LocalOrbitLabels`.

Finally the full integral subgroup preserves the lattice, and the completed
field automorphism preserves and reflects integrality. The resulting
semilinear invariance of the lattice gives `geometricTest` by the criterion
of `GeometricIntegralTest`.
