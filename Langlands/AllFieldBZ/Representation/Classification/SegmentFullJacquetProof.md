# Equal-block Jacquet modules of both segment endpoints

`Langlands.AllFieldBZ.Classification.segmentFullJacquet` has type
`SegmentFullJacquetStatement.{uF, uV} F T` for every nonarchimedean
local field package `F` and its topological data `T`, with independent
universe parameters for the field and the factors. Let \(A\) be an actual
supercuspidal representative of the beginning of a segment of length \(m\)
and cuspidal rank \(r\), and let \(\nu=|\det|\) use the residue-normalized
absolute value. For the normalized product of \(A,\nu A,\ldots,\nu^{m-1} A\),
normalized Jacquet restriction to the standard Levi of \(m\) blocks of
size \(r\) gives an actual equivariant equivalence to the increasing tensor
for any irreducible subrepresentation and to the decreasing tensor for any
irreducible quotient.

`segmentFullJacquet_of_adjacent` uses the composition law
`supercuspidalClassRealPowerTwist_add` to verify the adjacent twist relation
for the identity order and `Fin.revPerm`. The `edgeQuotientData` construction
uses the adjacent two-block structure theorem, slot Jacquet vanishing, and
the geometric filtration for an adjacent block merge. The calculation
`subrepresentation_jacquet_equiv` uses the equal-block geometric filtration
and the distinct scalars of its grades. For every nonidentity grade an
adjacent quotient detects that grade and omits the identity grade.
Evaluation at the identity, Jacquet exactness and the central eigenspace
comparison then identify the Jacquet module of the embedded representation
with the original inducing tensor. Applying this calculation to the
identity order gives the subrepresentation formula.

For an arbitrary irreducible quotient of the increasing product,
`segmentHeadExistence` gives a strong segment head. The head embeds in the
decreasing product by `segmentOppositeEndpoints`. The equivalence
`segmentInducedIsoOfRepresented` puts the head over the chosen representative
\(A\), and `IsIrreducibleHead.nonempty_equiv_of_quotient` identifies the
given quotient with that head using equality of quotient kernels.
Composing the equivalence with the head's embedding gives an embedding
of the given quotient into the decreasing product. The same
subrepresentation calculation with `Fin.revPerm` gives its decreasing
Jacquet tensor. The entry theorem supplies `adjacentSupercuspidalProductStructure`
to discharge the two-block premise.

The endpoint formulas are in Zelevinsky (1980), §3.1, printed pp. 180–181,
and §9.1 formula (*), printed p. 197. Proposition 2.10, printed p. 180,
relates the endpoints to the two orders. The two-block input is
Proposition 1.11(b), printed p. 175. The registered source is
`zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Original article](https://www.numdam.org/articles/10.24033/asens.1379/)
