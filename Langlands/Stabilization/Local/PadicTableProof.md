# Proof of simultaneous prescription on the regular rows

`PadicTable.padicTable` proves [the finite-row criterion](PadicTable.md)
for a nonarchimedean local field of characteristic zero. The choice of
functions in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.7, printed pp. 1238–1240, motivates the criterion.
For a given invariant open set \(U\) avoiding the exceptional fibres,
the question of realizing prescribed values \(b_j\) by a single test
reduces to solving the compatible row equations. Whether a particular
list of zeros and ones satisfies those equations depends on the rows.

## From a test to the equations

Set \(z(p)=I^G(p,\omega,f)\), the normalized ambient orbital integral.
For a test supported in \(U\), the weighted integrand vanishes on each
orbit outside it. Coherence of the source measures and
`Source.index_normalized_conj` give
\(z(g^{-1}p\theta(g))=\omega(g)^{-1}z(p)\). These are the two clauses
of `Table.Compatible`.

The lemma `evaluate` applies `SourceLevi.eval` with the given descent
laws at each representative \(r\) of row \(j\). It replaces the Levi
evaluation of the constant term by the ambient evaluation at \(a(r)\).
Thus the corresponding summand of `auxiliaryValue` is
\[
  \Delta_j(\delta_{1j},r)\,[M_r(F):M_r^0(F)]^{-1}z(a(r)).
\]
Summing gives `Table.row z j` even when different rows use the same
column. Only the values of \(z\) on the columns enter this identity.

## From compatible values to one test

Each column comes from a matched representative. By
`Factors.centralizer_le_ker` the twisting character is trivial on its
full rational Levi stabilizer. Ambient regularity identifies the
ambient stabilizer with the image of this subgroup by
`centralizer_map_eq`. The two characters agree there by the character
compatibility of the Levi measures.

Use strong induction on subsets of the finite set of columns. If two
distinct columns are rationally conjugate, delete the second, solve
the smaller problem, and recover the missing value by the inverse
character law on both the prescribed coordinates and the integrals.
Otherwise restrict to the columns in the open set. These represent
distinct rational orbits. Properness of the semisimple orbit maps,
the character kernel just checked and nonvanishing of the
discriminants permit `orbitalInterpolation` there. Both the requested
and attained values outside the open set are zero.

The lemma `evaluate` now gives all requested auxiliary
values at once. The support avoids the exceptional fibres, so the
clopen cutoff criterion `classOf_mem_away` puts the test in the
required domain. On another Levi whose common regular points miss
the open set, restriction gives zero at every such point. The
separation law `SourceRestriction.eq_of_eval` gives zero constant
term in the Levi quotient.
