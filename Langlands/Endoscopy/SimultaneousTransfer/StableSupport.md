# The support of stable orbital evaluations

The auxiliary tests of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, I.2.1, pp. 27–28, have compact support modulo the central
extension. The orbital sums of I.2.4, pp. 34–35, then have a useful support
bound for localization in I.4.12, p. 100.

`Auxiliary.meets K p` means there is a regular rational point upstairs
geometrically twisted conjugate to $p$ whose projection is rationally
twisted conjugate downstairs to an element of $K$. For each class in the
stable quotient with convergent integrals, `Stable.support` gives a compact
set $K$ downstairs meeting every stable class with nonzero evaluation in
this sense.

Indeed, take a representative test and a compact set containing the
projection of its nonzero locus. In a stable class failing to meet this set,
every term in the sum over rational representatives vanishes. On each
integration quotient evaluate the integrand at a representative. The
projection law of the action puts its argument over a conjugate of the
projected point. A nonzero value would contradict the choice of the class.
Thus each integral is zero, as is the stable evaluation.

`Stable.eval_covariance` also records the effect on evaluations of central
translation followed by geometric conjugacy. It applies the stable
covariance hypothesis for coherent measures to the chosen transversals
and evaluates the resulting equality of linear forms on a test. This gives
the inverse central character on quotient evaluations. The compact support
argument itself does not require that covariance hypothesis.
