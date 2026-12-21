# Smooth topology and continuity on both components

For the even orthogonal induction of AGIKMS (arXiv:2410.13504v3,
§§1.2–1.3, §1.7 and Appendix A.6) one must control the smooth topology on
the other component as well as on the special orthogonal subgroup. This
module derives the topological comparison for the abstract two-chart model.
`Component.topology` is induced from the product of the two smooth section
spaces by restriction. When the inducing representation is unitary,
`continuous_iff_joint` identifies continuous families with families whose
iterated right derivatives are all jointly continuous on the parameter space
times the full group. The proof applies the connected criterion in each open
chart. Left translation commutes with these derivatives, so the action of
the full group is jointly continuous.

With no reflection equation, `independentHomeomorph` has the two arbitrary
sections as its range. Under `FlatAt` and unitarity, `stableHomeomorph` has
one section as its range. For the second inverse, its other chart is the
map $f\mapsto A f(\tau(\cdot))$. The compact values of this map are continuous
since $\tau$ preserves the compact subgroup. The closed graph criterion
of `ArchimedeanFlatTopology` proves continuity in the smooth topology.

Flat transport and lifts of continuous connected intertwiners are continuous
by their restriction formulas, using unitarity for flat transport. For an
outer lift the proof also uses unitarity of the source and the joint derivative
criterion under the automorphism. Finally `continue_smooth` applies
`continue_compatible` to unitary inducing representations with admissible
target. The density of compact-finite vectors and the continuity of the two
reflections follow from the connected smooth topology and the compact-value
argument. Thus at a regular point only continuity of the connected operator
in the fixed picture is needed in addition to the scalar continuation and
initial compatibility hypotheses.
