# The original residue bound for both covers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VII.5.9, p. 830, uses the places of VI.5.6, pp. 697–699,
for the triple of VII.5.2 (1), pp. 814–816. `DescentRowPrimesStatement`
states the numerical comparison implicit here. Its input
`DescentGeometry.AmbientPrime X v` is the condition of VI.1.1, p. 592,
on the original group of `X`. It requires $p>5$ and
$p>N(X)[F_v:\mathbb Q_p]+1$, with absolute rank and Lie dimension
as in `Conventions.ExceptionalPlaces`. The comparison at a finite place
uses just this hypothesis and the realized row. It does not require any
change of places or any bound on the induction cost.

The intermediate rank bound uses the integral span `R.lattice R.left`
of the restrictions to the connected fixed torus in the simply connected
cover of the ambient derived group. The following observations motivate
the statement.

* `Realized.left_pairing` gives the entire pairing matrix of the first
  cover on these restrictions against the scaled coroot sums. For a
  semisimple group that matrix has rank equal to the absolute rank.
  The rational torus isomorphism of the triple gives the same rank for
  the second cover. Restriction cannot increase the rank of the original
  character lattice.
* Taking the zeroth twist power in `Realized.left_inj` bounds the number
  of signed roots by the ambient count. `T.τ` identifies the two counts.
  Adding the absolute ranks gives the Lie dimensions. The ambient
  comparison uses the geometric inner identification in the row.
* The maximum of the dimension and the totient bound is monotone in
  these two inputs, including rank zero. Both inequalities in the
  conclusion use the full completion degree.
* For each signed index $j$ of the **second** cover, `Realized.scale`
  gives the period of `R.ambient j` times the scale of `R.partner j`.
  The period is a positive cycle length among the absolute roots and
  hence at most the ambient dimension. The partner contributes $2$
  for a multipliable restriction and $1$ otherwise. This uses both
  lifts even when one restriction is twice the other, in either order.
  Each factor is prime to $p$, which suffices for `IsScaleUnit` in the
  completed integers. No bound by $p$ on their product is needed.

This file states the comparison. The unramifiedness of the two groups
is a separate condition.
