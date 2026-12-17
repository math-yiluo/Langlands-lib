# A common discrete spectrum in a closed invariant subspace

Let $M$ be a closed invariant subspace of a unitary representation $\pi$.
`IsSectionSpectrum` specifies a pairwise orthogonal family of irreducible
closed subrepresentations whose closed sum lies in $M$ and contains the
images of all compact operators into $M$ commuting with projections onto
closed invariant subspaces. This condition is useful when the smoothing
estimate holds on $M$ and the character formulas apply on the discrete
spectrum.

`exists_sectionSpectrum` takes an orthogonal decomposition of the discrete
part and retains the summands contained in $M$. For any such operator $T$,
commutation with the projection onto a summand $W$ gives $T(W)\subset W$.
Thus $T(W)\subset W\cap M$. The latter intersection is closed and invariant,
so irreducibility makes it zero or all of $W$. It follows by continuity that
$T$ carries the discrete part into the closed sum of the retained summands.
The range of $T$ lies in the discrete part by `KPTraceDiscreteRange`.
Commuting $T$ with the projection onto the discrete part therefore gives
the assertion on the full space. `IsSectionSpectrum.integral` applies this
argument to a trace-class integrated action using the commutation lemma of
the same module and compactness from Hilbert–Schmidt factorization.

`subspace_hilbertSum` and `IsSectionSpectrum.hilbertSum` realize the selected
summands as an internal Hilbert sum in their closed span. Finally
`occurrences_comap` uses the canonical isometric equivalence of a summand
with its realization in a smaller ambient space to transport separation
by occurrences of a local model when the actions agree there.
