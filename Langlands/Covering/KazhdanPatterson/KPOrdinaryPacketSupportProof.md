# Separating the cuspidal part of a linear outside fibre

`kpOrdinaryPacketSupport` proves `KPOrdinaryPacketSupportStatement`.
For a pair $z$, `ordinary_euler` writes the Euler polynomial as
$1-\operatorname{tr}(z)X+\det(z)X^2$. All indices in the matching fibre
therefore give equal Euler polynomials outside the chosen finite set.
`KPHasIsobaricParameters.unique` identifies any datum obtained from any
such index with the given datum $D$.

If some summand in the fibre lies in the cuspidal space, `cusp_blocks`
realizes it by a cuspidal operator realization $S$. At each place outside
the finite set and the exceptional set of a spectral presentation of $S$,
the intertwiner into the canonical space identifies the standard Hecke
scalars. These scalars recover the eigenvalues, giving the singleton block
product attached to $S$. Thus $D$ is this singleton. Any summand different
from the closure of $S$ would, by `other_blocks`, have a different multiset
of blocks, contrary to the uniqueness just proved. The indices are subtypes
of a set of subspaces, so equality with the same closure forces equality of
indices. The sum of compression weights reduces to its term at the chosen
index by `tsum_eq_single`.

Otherwise apply `generalLinearResidualHeckeCharacter` to the member
witnessing the hypothesis on $D$. Its blocks have positive ranks summing
to two and there is more than one block. Hence there are exactly two, each
of rank one. In `residual_blocks`, the standard Hecke scalars again identify
the outside eigenvalues almost everywhere. The Euler polynomial of the
finite sum of the two systems is their product, so their multiset gives
$D$ by the same uniqueness argument. The proof keeps the full noncuspidal
fibre.
