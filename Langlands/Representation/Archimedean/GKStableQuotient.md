# Simple intervals of stable subspaces

The quotient of a stable subspace \(W\) by a stable subspace \(U\subset W\)
carries the compact and Lie actions induced from \(W\).
In `isIrreducibleGKModule_stableQuotient_of_covBy`, the cover relation
gives a vector of \(W\) outside \(U\), so the quotient is nonzero. The
inverse image in \(W\) of each submodule of the quotient is a stable subspace
between \(U\) and \(W\). The cover relation forces it to be \(U\) or \(W\),
so the submodule of the quotient is zero or the whole quotient.

For a monotone family \(I\) of stable subspaces with \(I(0)=0\), take a
minimal index \(W\) at which a given simple constituent occurs. The
exact-sequence lemma applied to \(I(W)\to I(W)/I(U)\) places the constituent
in the quotient, since it is absent from \(I(U)\) for every \(U<W\).

The interval selection lemma uses the two chain conditions from the
finite-length argument. It first takes a minimal subspace satisfying a
property that fails at zero, then takes a maximal proper subspace of
that subspace. Minimality ensures the property fails at the lower end
of this simple interval.
