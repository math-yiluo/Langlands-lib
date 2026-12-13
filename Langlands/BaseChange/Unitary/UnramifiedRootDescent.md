# Descent in the lattice action

`actLattice` writes the action on the valuation lattice additively. At a
regular positive lattice element, the sign of a root precomposed with the
inverse action detects membership in the inversion set. This uses the positive
or negative alternative of `root_action`. If there are inversions, choose one
of least height, measured by evaluation on that lattice element. In any
positive decomposition both summands would have smaller height, so neither
would be inverted. This proves simplicity.

For a simple index \(j\) with singleton inversion set and
\(w\alpha_l=-\alpha_j\), `inversions_mul_simple` proves that left multiplication
by \(s_j\) removes exactly \(l\) from the inversion set of \(w\). Every other
positive root maps up to sign to an index different from \(j\), where the
simple reflection preserves positivity.

`exists_simple_transport` minimizes the number of inversions subject to
inverting a chosen root \(i\). This is possible in the finite Weyl group since
its own reflection inverts it. The inverse element also has an inversion,
hence a simple one. Removing the corresponding inversion of the original
element as above must remove \(i\) by minimality. The resulting product sends
\(i\) to that simple root with positive sign.

`transport_coroot` compares the conjugate reflection with the reflection in
the target root. Their product acts by adding the target root value times the
difference of the two proposed coroots. The target root vanishes on the
difference. Iteration on the target coroot thus adds twice this difference at
each step. Finite order and torsion freeness of the lattice force the
difference to vanish. Faithfulness now identifies the two reflections.
