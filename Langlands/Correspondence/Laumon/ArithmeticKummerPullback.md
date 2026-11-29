# Pullback of condensed Kummer lines

Let \(g : X \to Y\) be a map of schemes, \(n > 0\) an integer,
\(\ell\) a prime, \(\chi\) a character of \(\mathbf Z/n\) with values
in the algebraic closure of \(\mathbf Q_\ell\), \(f\) a global function
on \(Y\) and \(\zeta\) a global function on \(Y\) with
\(\zeta^n = 1\). The root scheme of the pullback \(g^\sharp f\) maps to
the root scheme of \(f\). The map is over the composite structure map
and intertwines translation by \(g^\sharp\zeta\) and by \(\zeta\).
Passing to the lifted cyclic group in the scheme universe preserves the
averaging projector, by reindexing its finite sum. These constructions
need no further hypothesis.

For the comparison, assume that \(X\) and \(Y\) are connected, that both
\(n\) and \(f\) are units in \(\Gamma(Y,\mathcal O_Y)\), and that
\(\zeta\) is a primitive \(n\)-th root of unity at the image of the
chosen point of \(X\) with values in a separably closed field. Then
\(g^\sharp f\) is a unit on \(X\), both root schemes are finite étale torsors under the cyclic group, and
the root-cover adjoint of the original character inclusion is
invertible. Pullback of the coefficient map along the equivariant cover
map gives an eigenmap onto the new character summand. Isotypic
recognition identifies its domain with the character projector image of
the pulled-back function; this is
`nonempty_iso_upperStar_condensedKummerLine`. Exactness of coefficient
pullback gives the same comparison for the degree-zero complexes in the
derived category, `nonempty_iso_derivedUpperStar_condensedKummerLine`,
under the same hypotheses.

This is the finite-level comparison for the pullback of the Kummer
sheaf along a map \(f : X \to \mathbf G_m\) in Laumon 1987,
Remarque (1.1.3.7), p. 140; the map to \(\mathbf G_m\) is the unit
condition on \(f\).
