# Rational matching classes of a compact regular argument

`DiagramMatchingClassesStatement` states the parametrization and the
multiplicity underlying Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.4, pp. 152–153, (1)–(2). It combines the compact parameter of
§§5.1–5.3 with the integral support calculation. This module proves two
auxiliary results and states the combined result.

The inputs are a regular row in rational diagram coordinates, the group
bound on the Levi, the ambient unit position, the compact decomposition
of a rational target $\gamma$, an unramified diagram at its torsion factor,
and the aligned pinned Lie and torus data with their differential. The
pinning, fixed regular direction, torality, quasi-split and regularity
conditions are those of `DiagramMatchingParameterStatement`. One can take
the original target of the row for $\gamma$, or use a rational representative
with the same diagram locus.

`diagram_row_change_target` justifies the latter choice. In Lean it changes
the target chart only at the argument of the row. The two inclusions of
diagram loci supply the two directions of the coefficient test. The source
chart, neutral groups and all fields used to realize the row remain the
same.

The conclusion supplies the matching parameter, a rational Levi chart
realizing the original row, and `DiagramClassEnumeration`. Write $\eta$
for the base of the twist, $N=M_\eta$ and $I=Z_M^\theta N$ on geometric
points. The twists are representatives for
$$
 M(F)\backslash\{y\in M(\bar F): (\sigma y)^{-1}y\in I
      \ \text{for every }\sigma\}/I .
$$
A twist survives if the rational Levi conjugacy class of $y\eta y^{-1}$
meets the twisted integral coset. `exists_integral_twist_representatives`
proves that we can take the surviving representatives with $y\eta y^{-1}$
itself in that coset. The proof indexes by the image of the twist locus
in the double quotient. It chooses a preimage in each class, multiplying
on the left by a rational element witnessing survival whenever possible.
This leaves the cocycle unchanged. Equality in the double quotient gives
coverage and separation.

For any system of representatives the set of surviving twists is finite
and nonempty. Nonemptiness uses integrality of $\eta$. At each twist take
representatives of the rational $yNy^{-1}$-orbits in the rational part of
the transported orbit of the parameter's shifted Lie vector $Z_0$.
Such a system exists, and the set at a twist can be empty. For any such
system the full family has geometric point map
$$
 \phi(y,Z)=\exp(Z)y\eta y^{-1}.
$$
Here $Z$ already includes the central shift and is in the transported Lie
algebra. The convention for `B.conj` requires the argument $y^{-1}$.
The ambient point map is the rational Levi chart applied to $\phi$.
The family covers the matching locus up to rational Levi conjugacy.
Any member conjugate into the ambient twisted unit lies over a surviving
twist.

Let $h$ be the number of surviving twists. For every numbering by
`Fin h` the sets of pairs over these twists are finite.
`SurvivingClasses` gives their rational class labels, conjugating elements,
transported subgroups and connected centralizers. It excludes missed
labels from the support of the unit. For each **reached** label $k$, put
$m=[Z_M(\delta_k)(F):M_{\delta_k}(F)]$. The full ambient centralizer lies
in the rational Levi, so the relative index in the statement is precisely
$m$. The label fibre has cardinality $h/m$, and its cardinality times $m$
equals $h$.

For the derivation use `DiagramMatchingParameterStatement`, change target
as above and apply `DiagramMatchingRowStatement`. The geometric torus part
of the parameter gives the divisibility needed by
`HyperspecialMatchingStatement`. The row realization supplies the locus,
connected subgroups and power conditions there. The containment of the
full centralizer follows from `componentIndex` since it is commutative
and contains the split subgroup defining the Levi.
