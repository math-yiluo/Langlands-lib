# Orbital convergence from a cocompact slice

Let \(A\) be a finite-dimensional algebra over a nonarchimedean local
field with its module topology. Let \(G=A^\times\), \(P\) a closed
locally compact subgroup with compact left coset space \(P\backslash G\),
and \(H\) the stabilizer of \(X\in A\). The algebra, groups and
stabilizer quotient carry their Borel structures.

Suppose a closed subset \(V\) of \(A\) is preserved by conjugation
by \(P\), with each such conjugation restricting to a homeomorphism
of \(V\). Equip \(V\) with a measure finite on compact sets and
positive on nonempty open sets. Let \(O\) be a nonempty open subset of
\(V\) contained in the conjugation orbit of \(X\). Assume that pushforward
of the restriction of the slice measure to \(O\) under conjugation
by \(p^{-1}\) scales it by \(\Delta_P(p)\). Here \(\Delta_P(p)\) is the
factor for pushforward of left Haar measure by right translation by \(p\).
`cocompactOrbitalMeasure` proves absolute convergence for any compatible
measure on \(H\backslash G\) for two-sided Haar measures on \(G\) and \(H\).

Compactness of \(P\backslash G\) gives a fiber-normalizing weight
\(\rho\) supported in a compact subset \(C\) of \(G\). Push forward
the product of \(\rho\,d\mu_G\) and the restricted measure on \(O\)
under \((g,y)\mapsto g^{-1}yg\). The slice modulus makes the inner
integral a modular-equivariant function of \(g\). Invariant normalized
integration gives conjugation invariance of the pushed-forward measure.
For a compact subset \(K\) of \(A\), only slice points in the compact
set of conjugates of \(K\) by \(C\) contribute, with the slice closed
in \(A\). The measure is therefore finite on compact sets.

This measure is nonzero and is carried by the orbit. Transfer it along
the homeomorphism between the orbit and the stabilizer quotient.
Uniqueness of invariant regular quotient measures compares it to the
specified compatible measure by a positive scalar. Compact support of
the test gives absolute convergence.

The argument formalizes the measure step in the convergence strategy
described by Kottwitz, *Harmonic analysis on reductive p-adic groups
and Lie algebras* (2005), §3.3. It uses the cocompact slice and the
relative invariance of its measure as geometric hypotheses.
