# Outside Satake characters of the simple trace comparison

`kpTraceLinearIndex r V` consists of positive-rank cuspidal classes satisfying
`KPLinearSupport r V`. This fixes rank $r+1$, imposes triviality on the split
centre and requires an attached spectral system defined outside $V$.
`kpTraceLinearIndex.of_fixed` constructs the prescribed index from the outside
fixed vectors using `kpLinearSupport_of_fixed`.

For this index set and a second family of outside parameters $u_j$,
`kpTraceSatakeFamily` evaluates the local spherical Hecke algebras at
`kpLinearParameters` and $u_j$, respectively. The standard Hecke elements
determine the Satake parameter by `eq_of_standardHeckeScalar_eq`. Consequently
the second family contributes to the selected character fibre precisely at
indices where the parameters agree at every place outside $V$. On the linear
side the fibre consists of a single class. Indeed, equality of parameters
implies equality of the Euler polynomials, so `KPHasIsobaricParameters.unique`
identifies the singleton multisets of cuspidal classes.

`kpTraceSatakeFamily.linear_hasSum` reindexes the spherical series of
`KPLinearTraceWeight` on this linear family. The range of the operator must
be fixed by the outside integral groups and the cuspidal compression must be
trace class. By `kpLinearTraceWeight_support` all omitted terms vanish, and
`kpLinearTraceWeight_summable_spherical` gives the sum before restriction.

`KPLinearSupport.unitary` supplies unitarizability on the linear side.
Assuming unitarizable linear realizations of the parameters $u_j$ as well,
`KPUnitarySatakeParameter.bound_star` gives a common integral bound and a
common adjoint test for the two families. Thus `kpTraceSatakeFamily.momentFamily`
constructs `kpTraceMomentFamily` from the limiting moment identities with a
common nonzero normalization. This argument does not assert that a given
covering representation has a unitarizable linear transfer or that equality
of parameters implies the character lifting identity.
