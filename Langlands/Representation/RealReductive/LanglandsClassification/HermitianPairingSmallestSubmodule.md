# A smallest nonzero submodule from an invariant Hermitian pairing

## Statement

Let \(\pi\) and \(\tau\) be admissible Hilbert representations of a real
reductive group. Suppose a complex-linear isometric equivalence \(e\) of
their Hilbert spaces gives an invariant pairing
\(\langle e(\pi(g)x),\tau(g)y\rangle=\langle e x,y\rangle\).
If the Harish-Chandra module of \(\tau\) has a largest proper submodule,
`HermitianPairingSmallestSubmoduleStatement` gives a nonzero submodule of the
Harish-Chandra module of \(\pi\) contained in every nonzero submodule.

## Proof

Let \(L\) be the closure of the largest proper submodule of the
Harish-Chandra module of \(\tau\). It is group-invariant and proper because
its intersection with the Harish-Chandra space recovers the original
submodule. The pullback \(A=e^{-1}(L^\perp)\) is a nonzero closed invariant
subspace of the Hilbert space of \(\pi\). Its Harish-Chandra vectors are dense
in \(A\) and form a nonzero submodule.

Given a nonzero submodule on the \(\pi\) side with closure \(M\), the
annihilator \((eM)^\perp\) is a proper closed invariant subspace on the
\(\tau\) side. Its Harish-Chandra vectors form a proper submodule, so their
closure \((eM)^\perp\) lies in \(L\). Taking annihilators gives
\(A\subseteq M\). Intersecting with the Harish-Chandra space of \(\pi\)
recovers the required inclusion of submodules.

## Sources

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV, Corollary
4.7, printed p. 85, deduce uniqueness of an irreducible submodule from a
pairing and a unique irreducible quotient of the dual induction. The Hilbert
argument above implements the annihilator step using the closure and recovery
results in Knapp, *Representation Theory of Semisimple Groups*, Theorem 8.9
and Corollary 8.10, printed p. 212.
