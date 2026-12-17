# Geometric deck translations of an equivariant kernel torsor

The geometric part of the descent argument uses `IsActionMap` and
`IsKernelTorsor` from the lattice quotient construction. It produces the
covering condition `ProEtale.IsGaloisAction` used in the Galois trace theorem.
All the translations are taken after extension to the algebraic closure.

## Lifts of a geometric point

Fix a point $y$ with values in a separably closed field $\Omega$. A lift of
$y$ through $f$ gives a section of the projection of the fibre to
$\operatorname{Spec}\Omega$. Projection to the source of $f$ recovers the
lift. If $f$ is finite, finiteness of the set of sections therefore gives
finiteness of the set of lifts. Applied at the identity, this proves
`finiteKernel`. For an étale surjection, one can choose a point over the
image of $y$ and lift $y$ through this point by separable closedness. The
resulting morphism respects the structure map because $f$ does. This proves
`surjective` on geometric points.

For étale $f$, each section of the fibre projection is an open immersion
by formal unramifiedness. Their images cover the fibre by the same lifting
argument. Given a family of lifts on an arbitrary test scheme, `locallyLift`
pulls back those opens. On each open the family factors through the section
by the lifting property of open immersions. Projecting to both factors gives
an equality of morphisms with the corresponding constant lift. This argument
also applies to nonreduced tests.

## Transporters and translations

The adjunction between composition with the field extension map and pullback
identifies a test of the base change with a test of the original scheme.
Under this identification, relative translation acts by the parameter
restricted to the test. Applying equivariance to this description proves
`translationComm`. The identity and product formulas follow from the
relative translation laws and commutativity of the group.

Given two maps into the geometric cover with equal composites, give their
test scheme the common structure map to the geometric point. After applying
the adjunction, the torsor condition supplies a transporter in the kernel.
On an open where this transporter is a constant geometric point, naturality
of the action and the adjunction identify the second map with the translate
of the first. The preceding open cover for lifts of the identity supplies
these opens, indexed by the geometric kernel. This proves `galois` without
requiring that the kernel split over the ground field.
