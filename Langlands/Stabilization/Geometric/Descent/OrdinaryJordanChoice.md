# A simultaneous ordinary Jordan basis

`OrdinaryJordanChoiceStatement` gives a criterion for using a single ambient
distribution basis in the ordinary descent problems indexed by a set `W`.
The central extension, character, places, ambient tests and initial basis
are fixed. The descendant group, component, central data, tests and basis
may vary with the slice.

Each `OrdinarySlice` supplies ordinary germ transport, a part, a semisimple
class and `BlockInput`. This requires the class of the slice to be the
specified orbit and the descendant unipotent basis to be compatible with
conjugation. On matching tests, each unipotent coordinate extends to the
ambient block span, each old block vector descends to the span of the
unipotent coordinates, and each prescribed orbital vector in that block
matches an individual unipotent coordinate.

For every ordered pair in `W` with the same part and class, require that
each unipotent vector on the first slice have a partner on the second.
Their evaluations must agree whenever the two descendant tests match
the same ambient test on their respective germs. This is `Compatible W`.

The statement identifies this condition with the existence of a choice
`L` of bases of all the ambient blocks having the following properties.

* For each slice in `W`, the component orbits of its unipotent labels
  correspond bijectively to the assembled ordinary labels of the slice.
  The form at the corresponding label is the transported unipotent form.
  For fixed `L` this equivalence is unique. The choice of `L` can vary.
* Assembly preserves every prescribed orbital form.
* For **every** coefficient family on the initial basis, the proper
  matching and elliptic input conditions are equivalent before and after
  assembly. Residual coordinates agree for every range and part.
* Under the original elliptic input conditions, the invariant elliptic
  coefficients agree at orbital labels. For every raw family, system
  of levels and orbital class, the projection assertions are equivalent.
  The noncentral comparison and the central comparison each hold after
  assembly exactly when they hold before it.

This is a change of basis result derived from the ordinary Jordan
description and component orbits in James Arthur, *A stable trace formula
II. Global descent formulas*, §1, pp. 11–16, for use in the setting of
§2, Proposition 2.1 and (2.8). The coefficient constructions come from
Arthur, *A stable trace formula I. General expansions*, §1 (1.4), §2
(2.4)–(2.6), §5 and §7 (7.1)–(7.4). The result leaves the analytic
inputs for the slices and the global coefficient identities to be proved
in the applications.
