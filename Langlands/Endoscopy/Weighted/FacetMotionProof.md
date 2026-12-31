# Rational motion with common Lie grade isomorphisms

`facetMotion` proves `FacetMotionStatement` by applying
`facetMotion_of_pairedMoveAll` from `FacetMotionPaired` to
`facetPairedMoveAll` from `FacetPairedMoveAllProof`. The latter theorem
allows arbitrary rational positions and depths. Under the good prime and
rank bounds, the reduction uses the common transport and the common
normalizing words to pair each chart with its identity recharting. It
obtains two rational moves $g,h$ from $v$ to $w$ whose inverse actions
preserve equality of leading terms at every depth.

Fix a depth $d$. The first move identifies the two lattices at depth $d$.
Passing to leading terms gives an additive equivalence
$\tau_d$ from the grade at $v$ to the grade at $w$ by
`Chart.Coordinates.exists_gradeEquiv_of_lattice_iff`.

To see why $h$ induces the same map, take a second-field representative $Y$
with leading term $a$ at $v$. By `descent`, choose a first-field lift $X$
of $a$ at $v$ and a second-field lift $Z$ of the leading term of $gX$ at
$w$. The inverse comparison for $gX$ and $Z$ shows that $h^{-1}Z$ has
leading term $a$ at $v$. Thus $Y-h^{-1}Z$ belongs to the strict lattice by
`Chart.Coordinates.leading_zero_iff`. Transporting this difference by $h$
puts $hY-Z$ in the strict lattice at $w$, so $hY$ has leading term
$\tau_d(a)$. The moves were chosen before $d$, giving both
`Chart.GradedMotion` conclusions for a single family of equivalences.
