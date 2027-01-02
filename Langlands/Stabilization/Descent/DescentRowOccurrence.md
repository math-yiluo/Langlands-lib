# A geometric row in the fibre of the projection

The representative belongs to `K.J p C.Y C.π h`. Write $y$ for its value,
a summation triple in the sense of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VII.5.1–3, pp. 812–818. The first
coordinate of $y$ gives the torus representative and the second contains
the actual child pair. The equation defining the fibre identifies the
projected label with $h$.

## Coordinate inputs

`AtRepresentative` uses the transported parameter change, an equality
for `K.raw` on all pairs at this representative, a geometric child chart
on the full endoscopic root system, and a comparison of the chosen
chambers with the geometric ones. `resolved` restricts the actual dual
torus coordinate along the map from the simply connected resolution.
`Projection` uses the ordinary matrix labels of `ParticularAdjoint.Table`
and the equation `Reads` for the given projection. Neither input requires
any of the two descended pinned groups or a nonstandard triple.

## Construction and comparisons

`AtRepresentative.site` uses the given parent frame, the restricted dual
coordinate, and the corrected action for `K.raw y.1 y.2.val`.
`AtRepresentative.child` uses the given comparison of chambers. The raw
pair agrees with $p$ in its torus point by membership of $y$ in the
summation set. It need not agree in its Weyl cocycle.

`DescentRowOccurrenceStatement` is a reduction to the named pinning,
root-system, cover, action, profile and assembly statements in its
hypotheses. It supplies a stable ambient base and works for **every** such
choice. It asks for a direction and a pair of pinning diagrams with the
following two identifications in the order of vol. 1, III.6.1,
pp. 376–378 and vol. 2, VII.5.2(1), pp. 815–817.

* On the active coroot lattice, the first pairs are cut out by the unit
  test at the label $h$. The formula `Table.weight_of_reads` evaluates
  this label on the scaled coroot sum. This gives the first selection in
  the folded system.
* The child conorm of $\epsilon$ gives the original child parameter point.
  After torus transport the second pairs are precisely the ordinary
  centralizer pairs at $\epsilon$.

`Site.Diagrams.Selection` contains the two based derived covers and the
rational projection square at a nonstandard triple $T$. The statement
asks for existence of such a triple with a realized row, and realization
at every supplied selection. `Realizes` keeps the same lifts in the
cover comparison, the row identities and the scale profiles. The last
clause specializes this conclusion to `r.T` for a row of local tests
`r` at the original set of places. The same geometry can be used for
all local profiles indexed by `C.rows h x k` at this summand $k$.

The statement assumes the representative and projection comparisons.
It neither changes a raw map in an existing comparison nor constructs
local tests, good places or their measure normalizations. It does not
assume a rational representative of the parameter. This file states the
reduction without proving it.
