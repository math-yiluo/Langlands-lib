# Local models of the discrete trace at tame places

For a KP trace cover of rank $r+1$ and a tame finite place $v$,
`KPTraceCoverData.tameSplit` chooses a normalized integral splitting of the
twisted local extension. The twisted and local cocycles agree pointwise.
Transporting the integral splitting existence theorem along their equality
gives the choice and `tameSplit_normalized` gives its normalization.

For a finite right invariant quotient measure, `exists_tameTraceModel` gives
an irreducible admissible local model of each genuine discrete summand, with
the isotypic relation for the twisted adelic embedding. Its vectors fixed by
the lifted integral subgroup form a line whenever this space is nonzero.

This is a consequence of `kpDiscreteFiniteComponent` and
`kpTameSphericalFixedLine`. The trace cover supplies the local homeomorphism,
`kpTraceIsotypic` gives genuineness for the local coefficient character, and
the diagonal cocycle identity follows from the local Hilbert pairing formula.
Tameness gives the unit absolute value of the degree used in the fixed line
argument.
