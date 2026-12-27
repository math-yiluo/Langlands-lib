# The cuspidal source before Weyl invariants

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.12, p. 97, equation (1), uses the Weyl invariants in the
cuspidal quotient of each Levi. The passage to invariants after (3)
uses an action on that quotient before taking fixed vectors. Here the
action comes from I.3.1, pp. 56–57, in the fixed measure coordinates
of `WeylAction`. The proof of stability below is derived from the
regular orbital identities and the geometry of the charts.

For a proper Levi label `p` of a local family `Z`, `A.jointKernel p d`
is the intersection of the kernels of the normalized constant terms
to the further source Levis listed by the tower `A`. It is defined on
the orbital quotient of `Z.M p`. The descent laws `d` supply the
constant terms and separation by common regular rows. By
`mem_chartCusp`, the source summand at `p` in `A.chartGrading coh d`
consists of exactly the elements of this intersection fixed by every
element of the rational twisted Weyl group.

Suppose `coh` gives coherence of the ambient orbital data.
`interior_of_cuspidal` shows that a common regular row where an element
of the joint kernel has nonzero evaluation avoids all the further
Levis, even up to rational conjugacy inside the Levi. Indeed the
evaluation after an inner conjugation differs by a unit, by
`SourceLevi.Normalizer.inner_eval`. On the indicated further Levi
it would evaluate a zero constant term.

For `SourceCharts.weyl_preserves` assume the tower has `SourceCharts`,
`p` is one of the chosen representatives and semisimple Levi descent
holds. Lift the Weyl element to a rational normalizer. To test a further
constant term after this action, use a direct chart from the smaller
Levi to the ambient group, given by `SourceCharts.incidence`. Its
regular rows suffice by separation. Each such row in the intermediate
Levi lies on an ambient orbit meeting a Levi of strictly higher degree.
Applying the normalizer preserves this ambient orbit. A nonzero
evaluation at the moved row would make it interior, contradicting
`Separated.other` from `SourceCharts.separation`. The normalizer
evaluation formula therefore gives zero on every test row.

`SourceCharts.cuspAction` restricts the Weyl representation using this
stability. `fixed_iff` identifies its invariants with the graded
condition on the underlying class. `projectCusp` averages this action
over the finite Weyl group, dividing by its order in \(\mathbb C\).
The average fixes every element of the graded summand and is onto it.
This argument requires neither matching tests nor a transfer image
identity. It does not construct the source charts or identify the
tower's joint kernel with that of a separately presented Levi family.
