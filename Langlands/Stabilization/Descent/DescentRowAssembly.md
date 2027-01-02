# From an admissible summand to a geometric row

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.1–2, pp. 812–817, the summation index includes a torus
representative and a child parameter. Here it is `y : K.Triple p`.
The nonstandard triple `T` has different indices, the two simply connected
pinned groups $G$ and $B$ obtained from the groups $\bar H$ and
$G'_\epsilon$ of VII.5.2(1), in this order.

`DescentGeometry.Site` fixes the parent frame, torus coordinates, geometric
root indexing, stable ambient base, dual point on the simply connected
torus and action for the **raw** pair `K.raw y.1 y.2.val`. Its `fold`
uses the coordinate of $p$. Admissibility of the given $y$ includes
`DescentMarking.Adjusts`, which identifies the two torus points and gives
the relative Weyl correction in the centralizer. A representative of the
point in the geometric torus suffices. There is no rationality requirement
on this representative.

`Site.Reads` requires the downstairs quasi-split groups in rational
chambers, their two root-pair sets, and equivariance for the raw action on
these sets. `Fold.Diagram` fixes the common height and action on the
projected lattice. Neither the matching of individual roots across the two
systems nor a nonstandard triple occurs in `Reads`.

`DescentRowAssemblyStatement` is a reduction using the dimension formula
of `DescentAmbientPinStatement`, the orbit laws of
`DescentRootFoldingStatement`, the comparison on covers in
`DescentFoldCoversStatement`, and `NonstandardProfilesStatement`. It states
uniqueness and existence of the triple with the rational projection square.
At each supplied triple satisfying that square it gives simultaneous lifts
and a realization of the explicit `Site.row` with these lifts. The
cocharacter comparison in III.6.1 of vol. 1, pp. 376–378, reads on each
vertex as the period of the first lift times the scale of the second.
`Site.Profiles` identifies this function on each simple component with
`Bound.scales T` and gives the corresponding numerical classification and
induction bound, including the empty diagram. Thus the orbit counts use
the second pinning on this same triple.

The reduction is stated here without proof. It is independent of the local
tests. At an index `z` in a fixed fibre `K.J p C.Y C.π h`, the summand is
`z.val`. At a chosen `Presentations.Row` the triple is its field `T`. The
statement does not identify an arbitrary pair of pinned groups with the
descended groups or impose a projection square on arbitrary local tests.
