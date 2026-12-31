# Proof of component extraction for the full Levi

`kRealComponent` proves `KRealComponentStatement`. It formalizes the last
invariant equality in the proof of (1) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.12,
pp. 490–491, for the full Levi. The invariant term from V.1.3,
pp. 474–475, and V.1.10, p. 489, is evaluation on the invariant quotient.

Consider the product description `KOrbital.dual` of the continuous dual.
For a single component, insertion of a distribution into this product
with zeros elsewhere preserves membership in the geometric span.
`single_mem_full` proves this by induction on the sum of submodules.
For a distribution over one class it uses `KOrbital.mem_over` in the
given component and zero membership in every other component.
`restrict_bijective` then assembles a tuple of distributions by adding
these insertions over the finite component set. Injectivity follows
from that of `KOrbital.dual`.

Write \(a_i\) for the isomorphism from the common Haar line to the
component line. Its inverse preserves the chosen coordinates and sends
the component Haar vector to the common Haar vector, since the ratio
of a measure to itself is one. By tensor induction `extend_coord` and
`project_coord` show that in these coordinates the test map is extension
by zero and the distribution map is restriction. In particular the two
Haar factors contribute \(m(a_i^{-1}n)\) on a global dual measure \(m\)
and component measure \(n\). `project_bijective` passes the bijection
through the distribution coordinate isomorphisms.

`fibre_coord` removes the inclusion of a single fibre on the underlying
continuous functional by tensor induction. Restriction there is exactly
`KOrbital.split_apply`. Finally, the image of a component test under the
quotient equivalence is a tuple supported on that component. In Haar
coordinates the final equality is the definition of precomposition with
`KOrbital.inject`.

The assertions of `KRealComponentStatement` are thus obtained as follows.
Bijectivity of the simultaneous projection is `project_bijective`.
Agreement with `KOrbital.split` on the fibre of a geometric semisimple class
combines `project_coord`, `KOrbital.split_apply` and `fibre_coord`.
In this last rewrite the domain is explicitly the measured fibre over
all semisimple \(t\) with `K.Conjugate s.val t`, by unfolding `kFullClasses`.
The component values of an extended test, its own coordinate in component
\(i\) and zero in every other component, follow from `extend_coord`,
because `KOrbital.equiv` sends `KOrbital.inject` of a component vector to
the tuple with that single entry. The invariant identity for an arbitrary
tensor \(d\) reduces, after rewriting by `extend_coord` and
`project_coord`, to the definition of `kComponentRestrict`.
