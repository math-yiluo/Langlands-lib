# Satake support and orbital support counts

Let \(\nu\) be an Iwasawa valuation with Borel \(B\) and level \(K\)
in a topological group \(G\). For any Hecke test \(a\),
`IwasawaValuation.satakeSupport` at \(\ell\) consists of the cosets
of valuation \(\ell\) where \(a\) is nonzero.

Suppose the cosets of valuation zero are precisely those represented
by elements of a subgroup \(U\), and \(J=U\cap K\) is compact open in
\(U\). Fix \(t\in B\) and suppose that \(u\mapsto t^{-1}u^{-1}tu\) is
a homeomorphism of \(U\) whose pushforward scales Haar measure on the
Borel \(\sigma\)-algebra of \(U\) by \(c\).
`IwasawaOrbitalCountStatement` says that the orbital support at \(t\)
is finite and that its cardinality is \(c\) times the cardinality of
the Satake support at \(\nu(t)\). The equality is in the extended
nonnegative reals.

This is a discrete-quotient form of the comparison of ordinary and
orbital integrals in Cartier, *Representations of \(p\)-adic groups:
a survey*, §4.1, Lemma 4.1, and §4.2, Theorem 4.1, proof step (B),
equation (21), in *Automorphic Forms, Representations and
\(L\)-Functions*, Part 1, Proc. Sympos. Pure Math. 33 (1979),
printed pp. 146–147.
