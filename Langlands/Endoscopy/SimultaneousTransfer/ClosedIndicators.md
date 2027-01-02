# Singular tests centered on closed rational orbits

`LocalMatching.ClosedIndicators` concerns the projection `singularSources`
of the boundary pairs in `SingularSources`. At every point $q$ of this
set $S$ whose rational twisted orbit is closed, there must be a
neighborhood $W$ such that each compact clopen neighborhood $V$ of $q$
contained in $W$ has a representative $f$ admitting a matching target
class and satisfying $f|_S=1_V|_S$. Agreement is on **all** of $S$.
Closedness here refers to the topology on rational points. No
identification of closed orbits with semisimple classes is needed.

`indicators_iff_closed` proves equivalence with the analogous test at
every point of $S$ over a nonarchimedean local field of characteristic
zero. The forward implication restricts the centers. For the converse,
`ClosedIndicators.patch` shrinks $W$ to a compact clopen neighborhood
$U$ of $q$ by local compactness and total disconnectedness. For a clopen
$V\subseteq U$ missing $q$, subtract the representatives for $U$ and
$U\setminus V$. Both contain $q$, and solvable tests form a submodule.
This gives representatives for every clopen subset of $U$.

Given an arbitrary $p\in S$, `RationalOrbit.exists_closed` gives a point
$q$ with closed orbit in the closure of the orbit of $p$. Conjugation
stability and closedness of $S$ put $q$ in $S$. For some rational $g$,
$c_g(p)\in U$, where $c_g$ denotes twisted conjugation. Test a clopen
neighborhood inside $c_g^{-1}(U)$ by taking its image and pulling back
the resulting representative. `solvable_pullConj` preserves solvability,
and conjugation stability of $S$ preserves agreement.

These are derived reductions for Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue* I.4.11(i), pp. 95–96. `existsMatches_iff_closed`
uses slice variation to deduce the individual transfer criterion via
`SingularIndicators`. With the tower, transport and reverse branch data of
`TransportCriterion`, `nonarchimedean_iff_closed` reduces the simultaneous
statement to `ClosedIndicators` at each ambient datum, assuming slice
variation there and on the indicated proper representatives.
`nonarchimedean_iff_closed_of_translation` obtains that variation from
the local translation formulas of `SliceTranslation`. Existence of the
representatives and the geometric and factor inputs remains conditional.
