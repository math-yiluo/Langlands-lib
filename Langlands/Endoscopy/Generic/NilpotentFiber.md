# Continuous invariants cutting out the nilpotent cone

The Fourier germ construction `HoweModelStatement` in the generic packet
argument of AGIKMS, Appendix D.1 and D.3, needs an invariant map with finitely
many coordinates over the ground field. This auxiliary statement supplies
its fiber at the origin for a matrix Lie algebra.

Let $E/F$ be a finite extension of fields with topologies making the ring
operations continuous, where $E$ carries the $F$-module topology. Continuity of field
inversion is unnecessary. Let $V$ be an $F$-linear subspace of square matrices
on a finite index set over $E$, with its subspace topology. Assume a subgroup
$G$ of the invertible matrices acts on $V$ by conjugation.

`NilpotentFiberStatement` says that for some $b$ there is a continuous
$G$-invariant map $\chi: V\to F^b$ for which $\chi(x)=\chi(0)$ holds exactly
when $x$ is nilpotent. It makes no assertion about the number of orbits in
this fiber or their relative topology.
