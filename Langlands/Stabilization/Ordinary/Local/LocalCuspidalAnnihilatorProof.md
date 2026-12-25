# Proof by a common clopen cutoff

`localCuspidalAnnihilator` first proves the assertion on tests. Since
every nonzero row entry preserves the invariant, for every neighborhood
of \(c\) all the rows over that neighborhood have support over the same
neighborhood. `RowsNear.transfer_vanishing` and detection give
\(C_j V_A\subseteq V_j\). The common kernel also maps into every \(V_j\).

Conversely, lift the test to a Schwartz–Bruhat function \(f\) via the
orbital realization. For each \(j\), choose a neighborhood on which all
the orbital evaluations of \(C_j f\) vanish. Finiteness allows a common
clopen neighborhood inside their intersection. Cut \(f\) down to the
inverse image of this neighborhood. The difference vanishes on the
fiber over \(c\), so `OrbitalSpace.test_mem_vanishing` puts its class
in \(V_A\).

On any regular matching row over the neighborhood the cutoff leaves
every source evaluation unchanged. On a row outside it the cutoff kills
all entries. `OrbitalGerm.dualMap_eval` evaluates these two sums, and
`Matching.Determines.eq_of_eval_eq` then shows that the cut test belongs
to the common kernel.

Take annihilators of the equality just proved. The annihilator of a
finite intersection is the sum of the annihilators. For each factor
`dual_comap` writes \(C_j^{-1}V_j\) as the kernel of \(C_j\) followed
by the quotient by \(V_j\). The range of its transpose is exactly
\(C_j^*(V_j^\perp)\), giving the second assertion.
