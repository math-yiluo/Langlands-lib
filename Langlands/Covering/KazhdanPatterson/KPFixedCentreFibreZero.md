# The character sum in a fixed fibre

For a family of local representations $\pi_{j,v}$, fix an index $i$ and a place $b$.
The fibre consists of the indices $j$ for which $\pi_{j,v}$ and $\pi_{i,v}$
are equivalent at every $v\ne b$. `kpFibreTrace` evaluates the character
of $\pi_{j,b}$ on a test and extends the resulting function of $j$ by
zero outside this fibre. `HasKPZeroFibre` says that it has finite support
and sum zero. Repeated indices for the same representation contribute with
their full multiplicity. Finiteness is asserted separately for each test.

This is an internal refinement of `HasKPFiniteTestLists.cancellation`.
The proof of `HasKPFiniteTestLists.zeroFibre` uses `memberSelector` and
`isolate` to select the types of $i$ away from the two auxiliary places.
A mismatch with the target at a free place makes the source product zero.
Selection at the first auxiliary place forces all contributing indices
to agree there too. On the fibre, invariance of the distribution under
equivalence makes every remaining factor away from $b$ constant. The term
at $i$ shows that the product of these factors times the common coefficient
is nonzero. Cancelling this scalar gives the unweighted identity, and the
finite support follows from the same isolation step.

`HasKPTypeComparison.zeroFibre` obtains the needed nonvanishing at the
first place by extraction and at the second from detection of the target.
It assumes agreement at both auxiliary places and a mismatch elsewhere.
`HasKPZeroFibre.of_add` allows subtraction of two identities for tests
$y+t$ and $t$, bounding the resulting support by a union of two finite sets.
