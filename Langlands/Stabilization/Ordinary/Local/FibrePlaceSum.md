# Removing the extra places in the sum of defects

Arthur, *A stable trace formula III*, §7, Corollary 7.5, pp. 114–116,
obtains (7.13) by first enlarging the set of places to make a given
fibre element admissible. `FibrePlaceSumStatement` gives the reduction
from the enlarged sum to the original one.

Let $E/F$ be a Galois splitting field of $T$. On the cocharacter lattice
take a Galois-stable submodule $Y$ (the coroot lattice in the application)
and a fixed dual character with nonidentity label. For each finite place
$v$ choose a place $w(v)$ above it. `FibreLabel.localMap` is the
decomposition homomorphism from the Galois group of the completions.
Let $S$ consist of the finite places in the enlarged sum. We require
the fixed rank on $Y$ at each of these places to equal the global one.
Write $V$ for the original finite places. The boundedness condition on
$x\in T(F)$ requires every splitting-field character to take a unit
value at every place above a place outside $V$ that does not split
completely in $E$.

For the scalar defects $e_v$, assume the isolated identity
$\sum_{v\in S} e_v=0$. For $v\in S\setminus V$ with nonidentity local
label, assume proportionality $B_v=e_v A_v$ on the unit test. In the
bounded case assume the following two consequences of the unramified
inputs in Arthur's argument.

* The standard fundamental lemma and intersection of the bounded class
  with the level identify $A_v$ with a stable unit integral of the kind
  `FibreLabel.UnitValue`. This uses `LocalTestData` with trivial central
  subgroup, open level, convergent measures, and a geometric conjugate
  of the regular point in the level of its component.
* The generalized fundamental lemma in its invariant unit form gives
  $B_v=0$.

The conclusions are nonidentity of every local label in $S$, vanishing
of $e_v$ on $S\setminus V$, and $\sum_{v\in S\cap V} e_v=0$. In
particular the nonvanishing of $A_v$ needed for cancellation follows
from the orbital integral. The isolated identity, the proportionality
formula and the two unramified inputs remain hypotheses of this
intermediate result.
