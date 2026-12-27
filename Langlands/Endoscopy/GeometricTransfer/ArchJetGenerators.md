# Generators for the continuous dual with prescribed support

In the archimedean support setting of Mœglin–Waldspurger, vol. 1, I.5.2,
consider a closed linear realization `J` of the localized test quotient
in a product of copies of $\mathbb C$, as in `KJet`. This module derives
a finite expansion and a criterion for support of a transpose from that
realization.

`J.form i` evaluates the $i$-th coordinate after localization. The
coordinate maps separate points because the realization is injective.
By `JetDual.span_of_injective` they span the continuous dual of the
localized space, using the realization of its algebraic bidual pairing
by evaluations supplied by `J.model.realized`. Mapping their span by
`ArchOrbital.supportedEquiv` and then by the subspace inclusion proves
`span_form`. Thus each supported distribution has a finite linear
expansion (`expansion`). Given any assignment of natural number orders
to the coordinates, vanishing of the coordinates up to some order forces
vanishing of this distribution (`bounded`). The proof takes the supremum
of the orders occurring in an expansion. It makes no uniqueness assertion
about the coefficients.

`pull_iff` reduces preservation of support under precomposition with a
continuous test map to testing the individual coordinates, by taking the
inverse image of the desired supported subspace under the linear transpose.
For a finite germ partition, the coordinates of the joint realization are
exactly the coordinates of the pieces applied to the same original test.
`GermPartition.span_piece_forms` and `GermPartition.pull_iff` give the
resulting span and support criterion directly in the indices of the pieces.
