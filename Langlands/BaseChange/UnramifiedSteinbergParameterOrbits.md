# Orbits of unramified Steinberg parameters with multiplicity

Let \(\zeta\in\mathbb C^\times\) have exact order \(r>0\). Suppose a finite
family of pairs \((n_i,z_i)\) of ranks and nonzero complex parameters
admits a permutation carrying each \((n_i,z_i)\) to \((n_i,\zeta z_i)\).
The theorem `unramifiedSteinbergParameterOrbits` reindexes the family by
pairs of an orbit index and \(j\in\{0,\ldots,r-1\}\). For a seed
\((m,w)\), the pair at position \(j\) in its orbit is \((m,\zeta^j w)\).
The same orbit may appear several times.

The permutation fixes the multiset of pairs under multiplication of the
parameter by \(\zeta\). From any member, closure under that multiplication
gives each pair in its full orbit. Exact order makes these \(r\) pairs
distinct, so one copy of the orbit can be removed as a submultiset.
Multiplication permutes the removed orbit, so multiset cancellation
shows that the remainder is still stable. Strong induction on the
multiset gives the seeds with multiplicity. Flattening their orbits and
matching occurrences by multiset equality gives the stated bijection.
