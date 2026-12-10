# Cohomology on a countable increasing union of opens

This module gives a criterion for vanishing on a countable increasing union.
It is the injectivity criterion from the derived inverse limit exact sequence
for a countable cover, proved directly in the complex of sections of an
injective resolution.

Let \(A_n\) be increasing open sets and write \(r_n\) for restriction from
\(A_{n+1}\) to \(A_n\). If the difference map \((b_n)_n \mapsto
(b_n-r_n(b_{n+1}))_n\) on families of degree \(q\) cohomology classes is
surjective, then a class of degree \(q+1\) vanishes on the union as soon as it
vanishes on each \(A_n\). This implies vanishing in degree \(q+1\) when the
restriction maps in that degree are zero at every step.

Choose local primitives of a global cocycle. Their successive restriction
differences are cocycles one degree lower. Surjectivity gives a family of
classes with that difference, so subtracting cycle representatives makes
the differences boundaries. Each term of an injective resolution is flasque.
Successive lifts of the cochains witnessing those boundaries allow one more
correction, after which the primitives agree on overlaps. The sheaf gluing
property gives a global primitive.

For a compact exhaustion, a class on the next interior that vanishes near
the current compact restricts to zero on the current interior. If every
compact has this neighborhood vanishing in all positive degrees, the
difference map is the identity in positive degrees. In degree zero it is
the difference map on actual sections, by the natural identification of
degree-zero cohomology with sections. This gives
`isZero_ordinaryCohomology_of_compactExhaustion`, which reduces ordinary
cohomology vanishing to the two inputs in this gluing step of Cartan's proof
(Exposé 19, §5).

`isZero_ordinaryCohomology_of_compactExhaustion_of_germs` uses the sections
defined as germs along the compacts. An ordinary section on the next interior
gives a germ along the current compact, and every such germ restricts to its
interior. The two composites agree with the transition maps in the two
sequences. The proof transports a solution of the difference equations for
germs to one for sections by these maps.
