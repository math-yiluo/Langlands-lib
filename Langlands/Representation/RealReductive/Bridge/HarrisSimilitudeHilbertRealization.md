# Realization of irreducible admissible Hilbert actions

For the admissibility and realization comparison in
`HarrisSimilitudeRepresentationBridge`, write \(K\) for the Cartan fixed
subgroup of the real Harris similitude group. Its faithful continuous
complex matrix realization gives uniformly dense scalar weights of
finite translation span. Averaging against these weights gives dense
\(K\)-finite vectors in any jointly continuous Hilbert action.

Choose a nonzero \(K\)-finite vector and express its orbit span as a
continuous matrix representation \(\tau\). Inclusion gives a nonzero
intertwiner from \(\tau\) to the Hilbert space, and admissibility makes
the space of such intertwiners finite-dimensional. Postcomposition with
a central element preserves this space. An eigenvector of
postcomposition has a nonzero value in the Hilbert space, which is an
eigenvector for the central element. Its eigenspace is closed and
group-invariant, so irreducibility makes it the whole Hilbert space.
On the positive scalar points the eigenvalues multiply by the group
action law and define a character into \(\mathbb C^\times\).

The differentiated-action construction now gives the Harris
representation on the original Hilbert space. To realize it in the
requested universe, take a Hilbert basis. Separability makes its index
type countable by `Langlands.Analysis.OperatorIdeals.countable_of_hilbertBasis`.
Reindex it by a lifted subset of \(\mathbb N\) and transport the
representation by the linear isometry to the resulting square-summable
sequence space.

The realization uses the Harris real group and its stabilizer from
Kottwitz, *On the \(\lambda\)-adic representations associated to some
simple Shimura varieties*, §§1 and 3. The compact averaging and universe
transport are consequences of the Hilbert and group structures.
