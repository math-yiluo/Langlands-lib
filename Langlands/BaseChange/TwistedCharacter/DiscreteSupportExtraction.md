# Extracting a σ-discrete twist at a prescribed support

`exists_sigmaDiscreteSeries_twist_of_not_mem_sigmaProperInducedSpan` implements
the one-factor extraction used in Rogawski, *Trace Paley–Wiener theorem in the
twisted case* (1988), Lemma 10.2. It starts with a twisted trace outside the
proper-induction span and returns a representation with the same exact
supercuspidal support and an invariant unramified twist that is a σ-discrete
series.

The support-restricted triangular argument reduces to stable standard traces.
A standard module with at least two blocks gives a proper induced trace. For
one block the standard module is irreducible and isomorphic to its head, so
it has the prescribed support. Its essentially tempered form supplies the
invariant unramified twist. If the tempered twist were a proper induction,
irreducibility and admissibility would descend to its inducing datum.
Its twisted trace would belong to the proper-induction span, which is stable
under twisting by the inverse character. Multiplication by the character and
its inverse cancels on test functions, giving membership for the original
standard trace as well.
