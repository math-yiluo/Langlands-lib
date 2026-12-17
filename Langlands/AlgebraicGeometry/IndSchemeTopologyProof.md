# Discreteness and dimension of a union of finite stages

`Langlands.IndSchemePresentation.geometricTopology_spec` proves
`GeometricTopologyStatement`. The test for opens follows from
`isOpen_iSup_iff` and the definitions of the induced and coinduced
topologies.

Suppose the stages are of finite type with finitely many rational points.
Each $X_n$ is Jacobson. Over the algebraically closed ground field, every
closed point comes from a rational point by `pointOfClosedPoint`.
The set of closed points is therefore finite. The Jacobson property
then makes $|X_n|$ discrete. Moreover `ext_of_apply_closedPoint_eq`
shows that the map $X_n(K)\to |X_n|$ is injective. Thus the image in
$|X_n|$ of the stage inverse image of any subset of $F(K)$ is an open
that cuts out exactly that inverse image. The test for opens proves
discreteness of $F(K)$.

Each discrete stage has topological Krull dimension at most zero, and
the supremum inherits the upper bound. Given a point of $F(K)$, exhaustion
gives a stage containing a lift. Its image singleton is an irreducible
closed subset, giving a lower bound of zero for that stage and hence for
the supremum.
