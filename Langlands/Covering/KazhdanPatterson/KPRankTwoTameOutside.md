# Spherical pairs of genuine discrete summands

`KPTraceCoverData.RankTwoTameScalars E u q z` records three conditions on a pair
$z$ of nonzero complex numbers. It is Hermitian in the sense of
`RankTwoMoments.Hermitian`, and the first and second standard Hecke scalars of
$u$ over $E$ are $\sqrt q\,(z_1+z_2)$ and $z_1z_2$. Here $q$ is a separate
argument because the two computations use different descriptions of the local
field. This definition compares the scalars directly.

`KPTraceCoverData.exists_tameOutside` treats rank two with twist zero at a tame
finite place. Assume a genuine discrete summand contains a nonzero vector fixed
by the lifted level. For any Haar measure on the local cover it supplies a pair
with `KPOutsidePrincipalEmbedding`. Under `KPRankTwoTamePowerActionStatement`
the same pair satisfies `RankTwoTameScalars` for the parameter recovered from
the compact corner tests. The standard scalars use `CompletionPadic.padicField`,
while the residue cardinality and uniformizer come from `LocalFieldData.ofInstances`
on the absolute value completion.

The proof uses `exists_tameTraceModel` and `kpTraceIsotypic` to realize the
local action by an irreducible admissible genuine unitarizable representation.
The fixed vector hypothesis passes to this model by isotypy. The nonzero
fixed space is a line, and `exists_rankTwo_spherical_embedding` embeds the model
in a genuine principal series. Its two uniformizer values give the required
pair. This construction needs no power-coset formula.

For the conditional scalar comparison, apply the local power action statement
to the embedding. On a nonzero vector of the fixed line,
`kpLocalSphericalParameter_eq`, `kpSphericalTestParameter_spec` and
`cornerAction_eq_distribution_smul` compute the same two actions from the
parameter of the summand. Cancellation gives the two scalar equalities.
