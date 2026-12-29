# Units supported on a clopen branch

`NeutralKernel.Support.Disc.branch_units` supplies the integral sections
used to form the norm in `tameBranchExtension`. Write $B$ for the local
branch ring and $i:\operatorname{Spec} B\to Y$ for the clopen immersion
into the cover pulled back to the disc. Given $a\in B^\times$, the resulting
section of the restriction of units evaluates to the image of $a$ in $F$
on the identity sheet and to one on each sheet indexed outside
$\langle h\rangle$.

## Gluing and support

`extend_clopen_unit` regards units as maps to the spectrum of the Laurent
polynomial ring via `Gm.unitsHomEquiv`. It glues $a$ on the branch with one
on its open complement using `NisnevichSquare.exists_glue_of_pair`. The
self-intersections give equal projections because both immersions are
monomorphisms. The mixed intersection is empty. Any translated branch
missing the image of $i$ factors through the complement, so the pullback
of this unit along it is one.

The sheet indexed by $g$ uses the transformation $\tau(g^{-1})$. In
`branchSheet_outside`, suppose its integral branch meets the image of $i$.
Every point of $\operatorname{Spec} B$ specializes to its closed point,
so that translated closed point also belongs to the closed image of $i$.
Its projection to the cover is $\tau(g^{-1})y$, which is closed because
$y$ is closed and the transformation is an isomorphism. Specializing a
preimage of this point along the original branch shows that
$\tau(g^{-1})y=y$. The stabilizer hypothesis then puts $g^{-1}$, and hence
$g$, in $\langle h\rangle$. This proves disjointness for every index outside
the subgroup.

## From the glued unit to sheet values

The equivalences `UnitRestriction.points` and `baseChangeBasePointsEquiv`
give an integral section from the glued unit on $Y$. For any such section,
`branch_loopPoint_section` identifies its loop point with restriction along
the puncture. Naturality of `UnitRestriction`, `generic_sheet` and
`Scheme.ΓSpecIso_naturality` then give `branch_section_value`. One may first
pull the unit back to the integral translated branch, identify its value in
$B$, and apply $B\to F$. At the identity, `branchSheet_one` identifies the
map with $i$ itself. For the other required indices the disjointness
argument applies.
