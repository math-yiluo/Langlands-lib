# Finite selections of ordinary inducing blocks

Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 153–156, (3.5.2)–(3.5.6), treats the lifted traces and the transition
between standard and irreducible characters. The prescription of values
after (3.5.12), p. 163, uses finitely many outer orbits. The following
criterion relates a collection of inducing blocks at a place to the finite
models in `FamilySystem.AtPlace.Inducing`.

For the basis $T_i$ of lifted traces on the symmetric tests $Q$, take an
ordinary test subspace $U$ on the same place group with the same Haar
measure. `InducingSeries` allows infinitely many ordinary blocks and
infinitely many constituent characters. The assumptions are as follows.

* The constituent actions $\pi_j$ have pairwise inequivalent simple
  [test cores](StandardTraceInterpolation.md) for a common test ideal.
  The ordinary inducing blocks have their [resolutions](StandardFourier.md)
  indexed by the irreducible labels of the cover with the prescribed
  central character. Each block and label pair $a$ has a distinct head
  $h(a)$ and a finite multiplicity function $m_a$ with natural values.
  Its standard character on $f\in U$ is
  $\sum_j m_a(j)\operatorname{tr}\pi_j(f)$. The head has multiplicity
  one. Every other contributing constituent has strictly lower weight.
* A nonempty finite list of automorphisms $\sigma_\omega$ gives a test in
  $Q$ by averaging $f\circ\sigma_\omega$ with weight $1/|\Omega|$.
  For each $i,\omega$ there is an essential lift in one of the blocks.
  The [transport](LiftedAverage.md) to this row preserves Haar measure
  and intertwines the lifted group actions with scalar one. Within a
  block, lifts conjugate up to the centre must be equal and come from the
  same $i$. Several translates of one index may have the same row.

`InducingSeriesStatement` concludes that every finite subset of the given
place basis has an ordinary standard trace model and compatible inducing
blocks. It assumes the stated composition and transport data for the
collection. The finite subset need not contain every lift in the blocks
it meets.
