# Transport from restriction columns and local rows

The two sums in J. Arthur, *A stable trace formula I. General
expansions*, §10, pp. 139–140, use induction at the original places
and the local comparison (8.2) at the added places. Here the former
is compared using the adjoint restriction coordinates of §5,
pp. 76–78. The latter uses a singleton set of added places.

`StableLevel.indexRow` reads the transfer factors and orbital values
from the extra-place factor of an unrestricted product index.
`indexStableIntegral` reads the stable value on a residual index,
using the stable unit integral for the full group and `s` for a proper
Levi. `IdentityAuxiliaries.indexStable` does this in the group named by
the flag. Realization at nonzero coefficient preserves all these values.

For a `SourceGeometry`, `Columns` requires equality of each restriction
entry with the entry for the product representative. On a flag the entry
includes the sum over the auxiliary projection fibre. An index outside
the parametrization must have zero column unless the product admits a
ramified integral presentation or the flag has zero stable integral,
respectively. `Rows` identifies the bounded supports and the two factors
on them for each product in a label orbit. These conditions are on the
unrestricted indices, independently of stable coefficient support.

`SourceGeometry.transport` assumes these conditions, coefficient recursion,
stability of the product sources in the base and auxiliary levels, and
`LocalExtensions` on the active orbits. The inverse of each orbit embedding
recovers the index of a retained term. Injectivity of the coordinate map
then gives equality of the distributions, hence equality on every test.
Reindexing the rows proves equality of the transferred integrals, and the
extension data give equality of the stable integrals. Related labels have
equal coefficients by recursion. For omitted terms, stability provides a
source index and the omission criteria place it outside the parametrization.
A column with all entries zero represents the zero distribution. This route
to `Transport` needs no choice of simultaneous transfers of constant terms.
It leaves the column identities, class identifications and local extension
models as geometric inputs.
